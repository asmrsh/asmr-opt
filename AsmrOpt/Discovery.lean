import AsmrOpt.Source
import AsmrOpt.Symbolic

namespace AsmrOpt

namespace Discovery

structure CertifiedRewrite (before : List Instr) where
  after : List Instr
  fewer : after.length < before.length
  sound : ∀ s, run before s = run after s

private def accept (before after : List Instr) (fingerprint : List Symbolic.Expr)
    (loaded : Symbolic.signature before = some fingerprint) : Option (CertifiedRewrite before) :=
  if fewer : after.length < before.length then
    if found : Symbolic.signature after = some fingerprint then
      some ⟨after, fewer, Symbolic.equivalent_of_signature before after
        (by simp [loaded]) (loaded.trans found.symm)⟩
    else none
  else none

private def operands : Instr → List Reg
  | .mov _ a b | .exchange a b | .lea a b _ => [a, b]
  | .complement r | .bswap r => [r]
  | _ => []

private def supported (instr : Instr) : Bool :=
  let regs := operands instr
  !regs.isEmpty && !regs.contains .rsp

private def displacementPool (code : List Instr) : List Disp32 := Id.run do
  let observed := code.filterMap fun i =>
    match i with | .lea _ _ d => some d.val | _ => none
  let mut values := []
  for d in observed do
    values := d :: -d :: values
  let mut candidates := []
  for a in observed do
    for b in observed do
      candidates := (a + b) :: (a - b) :: candidates
  let mut pool := []
  for value in observed ++ values.reverse ++ candidates.reverse do
    if value != 0 && !(pool.any fun d : Disp32 => d.val = value) then
      if fits : FitsDisp32 value then
        pool := pool ++ [⟨value, fits⟩]
        if pool.length == 4 then break
  return pool

private def instructions (regs : List Reg) (displacements : List Disp32) : List Instr := Id.run do
  let mut result := []
  for r in regs do
    result := .complement r :: .bswap r :: result
  for a in regs do
    for b in regs do
      result := .mov .w32 a b :: result
      if a != b then
        result := .mov .w64 a b :: result
      for d in displacements do
        result := .lea a b d :: result
  for (a, index) in regs.zipIdx do
    for b in regs.drop (index + 1) do
      result := .exchange a b :: result
  return result.reverse

private def windowPool (before : List Instr) (maxRegs : Nat) : Option (List Reg × Array Instr) :=
  let regs := (before.flatMap operands).eraseDups
  if regs.length > maxRegs || !before.all supported then none
  else some (regs, (instructions regs (displacementPool before)).toArray)

/-- Exhaustively try length 0, 1 and 2 in the finite operand pool of one window. -/
def search (before : List Instr) : Option (CertifiedRewrite before) := Id.run do
  let some (_, pool) := windowPool before 3 | return none
  match h : Symbolic.signature before with
  | none => return none
  | some fingerprint =>
    if let some result := accept before [] fingerprint h then return some result
    if before.length > 1 then
      for i in pool do
        if let some result := accept before [i] fingerprint h then return some result
    if before.length > 2 then
      for i in pool do
        for j in pool do
          if let some result := accept before [i, j] fingerprint h then return some result
    return none

structure Finding where
  first : Nat
  last : Nat
  before : List Instr
  rewrite : CertifiedRewrite before

private def scanBlock (block : Array (Nat × Instr)) (findings : Array Finding) :
    Array Finding := Id.run do
  let mut found := findings
  let mut start := 0
  while start + 1 < block.size do
    let mut advance := 1
    for length in [4, 3, 2] do
      if start + length ≤ block.size then
        let window := (block.extract start (start + length)).toList
        let code := window.map Prod.snd
        if let some rewrite := search code then
          let some (first, _) := block[start]? | continue
          let some (last, _) := block[start + length - 1]? | continue
          found := found.push ⟨first, last, code, rewrite⟩
          advance := length
          break
    start := start + advance
  return found

def scan (lines : Array SourceLine) : Array Finding := Id.run do
  let mut block := #[]
  let mut found := #[]
  for index in [:lines.size] do
    let line := lines[index]!
    if let some instr := line.instruction then
      if supported instr then
        block := block.push (index + 1, instr)
        continue
    if !line.transparent then
      found := scanBlock block found
      block := #[]
  return scanBlock block found

structure Window where
  first : Nat
  last : Nat
  before : List Instr
  registers : List Reg
  pool : Array Instr
  limit : Nat

private def windowAt (block : Array (Nat × Instr)) (start length : Nat)
    (exhaustive : Bool) : Option Window := do
  let (first, _) ← block[start]?
  let (last, _) ← block[start + length - 1]?
  let code := (block.extract start (start + length)).toList.map Prod.snd
  let (regs, pool) ← windowPool code (if exhaustive then 4 else 3)
  let limit := min (length - 1) (if exhaustive then 3 else 2)
  return ⟨first, last, code, regs, pool, limit⟩

def Window.candidateCount (window : Window) : Nat :=
  (List.range (window.limit + 1)).foldl (fun count depth => count + window.pool.size ^ depth) 0

private def Window.candidate (window : Window) (id : Nat) : Option (List Instr) := do
  if id == 0 then return []
  let count := window.pool.size
  if window.limit > 0 && id ≤ count then return [← window.pool[id - 1]?]
  let pair := id - count - 1
  if window.limit > 1 && pair < count * count then
    return [← window.pool[pair / count]?, ← window.pool[pair % count]?]
  if window.limit ≤ 2 then return ← none
  let triple := pair - count * count
  return [← window.pool[triple / (count * count)]?,
          ← window.pool[(triple / count) % count]?,
          ← window.pool[triple % count]?]

private def certifyWindow (window : Window) (ids : List Nat) (exhaustive : Bool) :
    Array Finding := Id.run do
  let mut certified := #[]
  match h : Symbolic.signature window.before with
  | none => return #[]
  | some fingerprint =>
    for id in ids do
      let some candidate := window.candidate id | continue
      if let some rewrite := accept window.before candidate fingerprint h then
        certified := certified.push ⟨window.first, window.last, window.before, rewrite⟩
        unless exhaustive do break
    return certified

structure Report where
  windows : Nat := 0
  registerSkips : Nat := 0
  enumerated : Nat := 0
  survivors : Nat := 0
  certified : Nat := 0
  deriving Inhabited

def Report.merge (a b : Report) : Report :=
  ⟨a.windows + b.windows, a.registerSkips + b.registerSkips, a.enumerated + b.enumerated,
   a.survivors + b.survivors, a.certified + b.certified⟩

def Report.line (report : Report) : String :=
  s!"Exhaustive: {report.windows} windows, {report.registerSkips} over register cap, " ++
    s!"{report.enumerated} candidates, {report.survivors} GPU survivors, " ++
    s!"{report.certified} certified, {report.survivors - report.certified} unresolved"

private structure BatchState where
  windows : Array Window := #[]
  found : Array Finding := #[]
  last : Nat := 0
  report : Report := {}

private def flushBatch (state : BatchState) (exhaustive : Bool)
    (filter : Array Window → IO (Array (List Nat))) : IO BatchState := do
  if state.windows.isEmpty then return state
  let candidates ← filter state.windows
  unless candidates.size == state.windows.size do
    throw <| IO.userError "candidate filter returned the wrong number of windows"
  let mut found := state.found
  let mut last := state.last
  let mut report := state.report
  for (window, ids) in state.windows.zip candidates do
    if exhaustive || window.first > last then
      let certified := certifyWindow window ids exhaustive
      if exhaustive then
        report := report.merge ⟨1, 0, window.candidateCount, ids.length, certified.size⟩
      found := found ++ certified
      if !certified.isEmpty then
        last := window.last
  return ⟨#[], found, last, report⟩

/-- Batch filters may suggest candidates. Only a successful Lean check emits a finding. -/
def scanBatched (lines : Array SourceLine) (exhaustive : Bool)
    (filter : Array Window → IO (Array (List Nat))) : IO (Array Finding × Report) := do
  let mut state : BatchState := {}
  let mut block := #[]
  let lengths := if exhaustive then [8, 7, 6, 5, 4, 3, 2, 1] else [4, 3, 2]
  for index in [:lines.size + 1] do
    if let some line := lines[index]? then
      if let some instr := line.instruction then
        if supported instr then
          block := block.push (index + 1, instr)
          continue
      if line.transparent then continue
    for start in [:block.size] do
      for length in lengths do
        if start + length ≤ block.size then
          if let some window := windowAt block start length exhaustive then
            state := { state with windows := state.windows.push window }
            if state.windows.size == 256 then
              state ← flushBatch state exhaustive filter
          else if exhaustive then
            state := { state with report := state.report.merge { registerSkips := 1 } }
    block := #[]
  state ← flushBatch state exhaustive filter
  return (state.found, state.report)

private def regTerm : Reg → String
  | .rax => ".rax" | .rcx => ".rcx" | .rdx => ".rdx" | .rbx => ".rbx"
  | .rsp => ".rsp" | .rbp => ".rbp" | .rsi => ".rsi" | .rdi => ".rdi"
  | .r8 => ".r8" | .r9 => ".r9" | .r10 => ".r10" | .r11 => ".r11"
  | .r12 => ".r12" | .r13 => ".r13" | .r14 => ".r14" | .r15 => ".r15"

private def dispTerm (disp : Disp32) : String := s!"⟨({disp.val}), by decide⟩"

private def instructionTerm : Instr → String
  | .mov .w32 src dst => s!".mov .w32 {regTerm src} {regTerm dst}"
  | .mov .w64 src dst => s!".mov .w64 {regTerm src} {regTerm dst}"
  | .complement dst => s!".complement {regTerm dst}"
  | .bswap dst => s!".bswap {regTerm dst}"
  | .exchange a b => s!".exchange {regTerm a} {regTerm b}"
  | .lea base dst disp => s!".lea {regTerm base} {regTerm dst} {dispTerm disp}"
  | .stackAdjust disp => s!".stackAdjust {dispTerm disp}"
  | .push src => s!".push {regTerm src}"
  | .pop dst => s!".pop {regTerm dst}"

private def codeTerm (code : List Instr) : String :=
  "[" ++ ", ".intercalate (code.map instructionTerm) ++ "]"

def Finding.certificate (finding : Finding) (file : String) (number : Nat)
    (bidirectional : Bool := false) : String :=
  let replacement := finding.rewrite.after
  let summary := if replacement.isEmpty then "-- replacement: empty\n" else
    "-- replacement:\n" ++ String.join (replacement.map fun i => "--   " ++ formatInstr i ++ "\n")
  let before := codeTerm finding.before
  let after := codeTerm replacement
  let reverse := if bidirectional then
      s!"theorem reverse_{number} (s : State) :\n" ++
      s!"    run {after} s =\n" ++
      s!"      run {before} s :=\n" ++
      s!"  (rewrite_{number} s).symm\n\n"
    else ""
  s!"-- {repr file}:{finding.first}-{finding.last}\n" ++ summary ++
    s!"theorem rewrite_{number} (s : State) :\n" ++
    s!"    run {before} s =\n" ++
    s!"      run {after} s := by\n" ++
    "  exact Symbolic.equivalent_of_signature _ _ (by decide) (by decide) s\n\n" ++ reverse

end Discovery
end AsmrOpt
