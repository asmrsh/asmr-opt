import AsmrOpt.Gpu
import AsmrOpt.Algorithm
import AsmrOpt.Base64

open AsmrOpt
open System (FilePath)

private def help : String :=
  "asmr-opt rules          List Lean theorem names\n" ++
  "asmr-opt scan PATH [--allow-xchg]      Scan a GAS file or a directory of .s files\n" ++
  "asmr-opt rewrite FILE [--allow-xchg]   Validate and print rewritten GAS source\n" ++
  "asmr-opt algorithm scan PATH      Find verified replacements for supported GAS functions and macros\n" ++
  "asmr-opt algorithm rewrite FILE   Validate and print a declared algorithm replacement\n" ++
  "asmr-opt discover PATH [--fragments] [--gpu] [--exhaustive] [--files-from]   Search windows and print Lean certificates\n"

private def readSource (file : FilePath) : IO String := do
  let bytes ← IO.FS.readBinFile file
  let some source := String.fromUTF8? bytes
    | throw <| IO.userError "expected UTF-8 GAS source"
  if source.contains (Char.ofNat 0) then
    throw <| IO.userError "NUL bytes are unsupported"
  return source

private def load (file : FilePath) (allowXchg : Bool) : IO (String × Result) := do
  let source ← readSource file
  let result ← IO.ofExcept (optimize source allowXchg)
  return (source, result)

-- Run the reader concurrently so GNU as cannot block on a full stderr pipe.
private def assemble (source : String) : IO Unit := do
  let (input, child) ← (← IO.Process.spawn {
    cmd := "as", args := #["--64", "--fatal-warnings", "-o", "/dev/null", "-"],
    stdin := .piped, stdout := .null, stderr := .piped }).takeStdin
  let errors ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  let writer ← IO.asTask (input.putStr source *> input.flush) Task.Priority.dedicated
  let written ← IO.wait writer
  let status ← child.wait
  let errors ← IO.ofExcept (← IO.wait errors)
  if status != 0 then
    throw <| IO.userError (trim errors)
  IO.ofExcept written

private def scanFile (allowXchg : Bool) (file : FilePath) : IO Nat := do
  let (source, result) ← load file allowXchg
  assemble source
  for match' in result.findings do
    let stack := if match'.stackBytes == 0 then "" else s!"  -{match'.stackBytes} B stack"
    IO.println s!"{file}:{match'.first}-{match'.last}  {match'.rule.theoremName}  -{match'.removed.length} instruction(s){stack}"
  return result.removed

private partial def scanDir (dir : FilePath) (extensions : List String)
    (scan : FilePath → IO Nat) : IO (Nat × Nat × Nat) := do
  let mut scanned := 0
  let mut skipped := 0
  let mut removed := 0
  let entries := (← dir.readDir).qsort (fun a b => a.fileName < b.fileName)
  for entry in entries do
    if entry.fileName.startsWith "." || entry.fileName == "build" then
      continue
    match (← entry.path.symlinkMetadata).type with
    | .dir =>
      let (n, k, r) ← scanDir entry.path extensions scan
      scanned := scanned + n
      skipped := skipped + k
      removed := removed + r
    | .file =>
      if (entry.path.extension).any extensions.contains then
        try
          removed := removed + (← scan entry.path)
          scanned := scanned + 1
        catch err =>
          IO.eprintln s!"{entry.path}: skipped: {err}"
          skipped := skipped + 1
    | _ => pure ()
  return (scanned, skipped, removed)

private structure AlgorithmHit where
  symbol : String
  first : Nat
  last : Nat
  declared : Bool
  marker : String
  forward : Lean.Name
  reverse : Lean.Name
  cost : String
  output : String

private def loadAlgorithm (source : String) : IO (Option AlgorithmHit) := do
  if let some hit := Algorithm.find source then
    discard (IO.ofExcept (parseSource source))
    assemble source
    assemble hit.output
    return some ⟨hit.symbol, hit.first, hit.last, hit.declaresABI, hit.rule.marker,
      hit.rule.forward, hit.rule.reverse, hit.rule.cost, hit.output⟩
  let some hit := Base64.find source | return none
  assemble source
  assemble hit.output
  return some ⟨"b64_encode6", hit.first, hit.last, hit.declared, Base64.marker,
    `AsmrOpt.Base64.scalarToVectorEncode6, `AsmrOpt.Base64.vectorToScalarEncode6,
    Base64.cost, hit.output⟩

private def scanAlgorithm (file : FilePath) : IO Nat := do
  let some hit ← loadAlgorithm (← readSource file) | return 0
  IO.println s!"{file}:{hit.first}-{hit.last}  {hit.symbol}  {hit.forward}"
  IO.println s!"  reverse: {hit.reverse}; dynamic instructions: {hit.cost}"
  unless hit.declared do IO.println s!"  rewrite requires {hit.marker}"
  return 1

private def discoverFile (fragments bidirectional : Bool) (next : IO.Ref Nat)
    (scan : Array SourceLine → IO (Array Discovery.Finding)) (file : FilePath) : IO Nat := do
  let source ← readSource file
  let lines ← IO.ofExcept (if fragments then parseFragments source else parseSource source)
  unless fragments do assemble source
  let findings ← scan lines
  if !findings.isEmpty then
    let replacements := findings.toList.flatMap (fun hit => hit.rewrite.after)
    assemble (".text\n" ++ String.join (replacements.map fun i => formatInstr i ++ "\n"))
  for hit in findings do
    let number ← next.get
    IO.print (hit.certificate file.toString number bidirectional)
    next.set (number + 1)
    IO.eprintln s!"{file}:{hit.first}-{hit.last}  {hit.before.length} → {hit.rewrite.after.length} instruction(s)"
  return findings.size

private def scanManifest (file : FilePath) (scan : FilePath → IO Nat) : IO (Nat × Nat × Nat) := do
  let some manifest := String.fromUTF8? (← IO.FS.readBinFile file)
    | throw <| IO.userError "expected a UTF-8 file list"
  let mut scanned := 0
  let mut skipped := 0
  let mut hits := 0
  let mut seen : Std.HashSet String := {}
  for entry in manifest.splitOn (String.singleton (Char.ofNat 0)) do
    unless entry.isEmpty || seen.contains entry do
      seen := seen.insert entry
      let source := FilePath.mk entry
      try
        unless (← source.symlinkMetadata).type == .file do
          throw <| IO.userError "expected a regular file"
        hits := hits + (← scan source)
        scanned := scanned + 1
      catch err =>
        IO.eprintln s!"{source}: skipped: {err}"
        skipped := skipped + 1
  return (scanned, skipped, hits)

private def discoverPath (path : String) (fragments fromManifest bidirectional : Bool)
    (scan : Array SourceLine → IO (Array Discovery.Finding)) : IO UInt32 := do
  let next ← IO.mkRef 1
  let file := FilePath.mk path
  let discover := discoverFile fragments bidirectional next scan
  if fromManifest && (← file.symlinkMetadata).type != .file then
    throw <| IO.userError "expected a regular file containing the input paths"
  let kind := (← file.symlinkMetadata).type
  unless kind == .dir || kind == .file do
    throw <| IO.userError "expected a regular file or directory"
  IO.print "import AsmrOpt\n\nopen AsmrOpt\n\n"
  if fragments then
    IO.eprintln "Fragment mode: proofs refer to literal instruction windows."
  if kind == .dir || fromManifest then
    let extensions := if fragments then ["s", "S", "inc"] else ["s"]
    let (scanned, skipped, hits) ← if fromManifest then scanManifest file discover
      else scanDir file extensions discover
    IO.eprintln s!"{scanned} file(s) scanned, {skipped} skipped, {hits} Lean certificate(s)"
    if scanned == 0 && skipped > 0 then return 2
  else
    let hits ← discover file
    IO.eprintln s!"{hits} Lean certificate(s)"
  return 0

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--help"] | ["-h"] | [] => IO.print help
    | ["rules"] =>
      for rule in Rule.all do
        IO.println s!"AsmrOpt.{rule.theoremName}"
    | ["algorithm", "scan", path] =>
      let file := FilePath.mk path
      match (← file.symlinkMetadata).type with
      | .dir =>
        let (scanned, skipped, hits) ← scanDir file ["s", "S"] scanAlgorithm
        IO.eprintln s!"{scanned} file(s) scanned, {skipped} skipped, {hits} algorithm replacement(s)"
        if scanned == 0 && skipped > 0 then return 2
      | .file =>
        let hits ← scanAlgorithm file
        IO.eprintln s!"{hits} algorithm replacement(s)"
      | _ => throw <| IO.userError "expected a regular file or directory"
    | ["algorithm", "rewrite", path] =>
      let file := FilePath.mk path
      unless (← file.symlinkMetadata).type == .file do
        throw <| IO.userError "expected a regular file"
      let source ← readSource file
      let some hit ← loadAlgorithm source
        | throw <| IO.userError "no supported algorithm found"
      unless hit.declared do
        throw <| IO.userError s!"rewrite requires {hit.marker}"
      IO.print hit.output
    | "scan" :: path :: flags =>
      unless flags.isEmpty || flags == ["--allow-xchg"] do
        throw <| IO.userError "expected scan PATH [--allow-xchg]"
      let scan := scanFile (!flags.isEmpty)
      let file := FilePath.mk path
      match (← file.symlinkMetadata).type with
      | .dir =>
        let (scanned, skipped, removed) ← scanDir file ["s"] scan
        IO.eprintln s!"{scanned} file(s) scanned, {skipped} skipped, {removed} removable instruction(s)"
        if scanned == 0 && skipped > 0 then return 2
      | .file =>
        let removed ← scan file
        IO.eprintln s!"{removed} removable instruction(s)"
      | _ => throw <| IO.userError "expected a regular file or directory"
    | "discover" :: path :: flags =>
      unless flags.all (fun flag => ["--fragments", "--gpu", "--exhaustive", "--files-from"].contains flag) &&
          flags.eraseDups == flags do
        throw <| IO.userError "expected discover PATH [--fragments] [--gpu] [--exhaustive] [--files-from]"
      let fragments := flags.contains "--fragments"
      let exhaustive := flags.contains "--exhaustive"
      let fromManifest := flags.contains "--files-from"
      if exhaustive || flags.contains "--gpu" then
        return ← Gpu.withFilter fun filter => do
          let totals ← IO.mkRef ({} : Discovery.Report)
          if exhaustive then
            IO.eprintln "Exhaustive bounds: 1–8 source instructions, at most 4 registers and 3 replacement instructions."
          let status ← discoverPath path fragments fromManifest exhaustive fun lines => do
            let (findings, report) ← Discovery.scanBatched lines exhaustive filter
            totals.modify (fun total => total.merge report)
            return findings
          if exhaustive then IO.eprintln (← totals.get).line
          return status
      return ← discoverPath path fragments fromManifest false (fun lines => pure (Discovery.scan lines))
    | "rewrite" :: path :: flags =>
      unless flags.isEmpty || flags == ["--allow-xchg"] do
        throw <| IO.userError "expected rewrite FILE [--allow-xchg]"
      let file := FilePath.mk path
      unless (← file.symlinkMetadata).type == .file do
        throw <| IO.userError "expected a regular file"
      let (source, result) ← load file (!flags.isEmpty)
      assemble source
      if result.removed > 0 then assemble result.output
      IO.print result.output
    | _ =>
      IO.eprint help
      return 2
    return 0
  catch err =>
    IO.eprintln s!"asmr-opt: {err}"
    return 2
