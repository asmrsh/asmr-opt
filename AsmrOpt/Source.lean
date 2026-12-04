import AsmrOpt.Rules

namespace AsmrOpt

def trim (s : String) : String := s.trimAscii.toString

private def words (s : String) : List String :=
  (s.splitToList Char.isWhitespace).filter (!·.isEmpty)

private def regNames : List (Reg × String × String) :=
  [(.rax, "%rax", "%eax"), (.rcx, "%rcx", "%ecx"), (.rdx, "%rdx", "%edx"),
   (.rbx, "%rbx", "%ebx"), (.rbp, "%rbp", "%ebp"), (.rsi, "%rsi", "%esi"),
   (.rdi, "%rdi", "%edi"), (.r8, "%r8", "%r8d"), (.r9, "%r9", "%r9d"),
   (.r10, "%r10", "%r10d"), (.r11, "%r11", "%r11d"), (.r12, "%r12", "%r12d"),
   (.r13, "%r13", "%r13d"), (.r14, "%r14", "%r14d"), (.r15, "%r15", "%r15d")]

private def parseReg (width : Width) (text : String) : Option Reg := do
  let name := (trim text).toLower
  let (reg, _, _) ← regNames.find? fun (_, q, l) =>
    name == (match width with | .w64 => q | .w32 => l)
  return reg

private def parseInstr (op operands : String) : Option Instr := do
  match op.toLower with
  | "movq" | "movl" =>
    let width := if op.toLower == "movq" then Width.w64 else Width.w32
    let [src, dst] := operands.splitOn "," | none
    return .mov width (← parseReg width src) (← parseReg width dst)
  | "notq" => return .complement (← parseReg .w64 operands)
  | "bswapq" => return .bswap (← parseReg .w64 operands)
  | _ => none

private def symbolStart (c : Char) : Bool := c.isAlpha || c == '_'

private def symbol (s : String) : Bool :=
  match s.toList with
  | '.' :: c :: rest | c :: rest =>
    symbolStart c && rest.all (fun ch => symbolStart ch || ch.isDigit)
  | [] => false

private def directive (s : String) : Bool :=
  match words s with
  | [".text"] => true
  | [".globl", name] | [".global", name] => symbol name
  | op :: rest =>
    let args := (" ".intercalate rest).splitOn "," |>.map trim
    match op, args with
    | ".type", [name, "@function"] => symbol name
    | ".size", [name, expr] => symbol name && expr == ".-" ++ name
    | ".section", [".note.GNU-stack", "\"\"", "@progbits"] => true
    | _, _ => false
  | _ => false

private def operandChars : Char → List Char → Bool
  | _, [] => true
  | _, '.' :: c :: rest => symbolStart c && operandChars c rest
  | prev, '-' :: c :: rest =>
    (prev.isWhitespace || prev == '$' || prev == ',') && c.isDigit && operandChars c rest
  | _, c :: rest =>
    (c.isAlphanum || c.isWhitespace || "_$%,()".contains c) && operandChars c rest

private def opaqueInstruction (op operands : String) : Bool :=
  let op := op.toLower
  let zero := ["ret", "retq", "nop", "leave", "leaveq", "syscall", "ud2", "cqto",
               "cld", "stc", "clc", "endbr64", "endbr32", "pause"]
  let prefixes := ["lock", "rep", "repe", "repz", "repne", "repnz", "data16",
                   "addr16", "addr32", "bnd", "notrack", "cs", "ds", "es", "fs", "gs", "ss"]
  if operands.isEmpty then zero.contains op
  else
    op.toList.all Char.isAlphanum && !(op.startsWith "rex") &&
      !prefixes.contains op && operandChars ' ' operands.toList

structure SourceLine where
  original : String
  instruction : Option Instr := none
  comment : String := ""
  transparent : Bool := false
  deriving Inhabited

private def parseLine (raw : String) : Except String SourceLine := do
  let codeStart := (raw.takeWhile (· != '#')).toString
  let code := trim codeStart
  unless codeStart.toList.all (fun c => c == '\t' || c == '\r' || (32 ≤ c.toNat && c.toNat < 127)) do
    throw "expected ASCII GAS syntax"
  let untouched : SourceLine := { original := raw }
  if codeStart.toList.dropLast.contains '\r' then
    throw "unexpected carriage return"
  if code.isEmpty then
    if (trim raw).startsWith "#APP" || (trim raw).startsWith "#NO_APP" then
      throw "GAS preprocessor mode switches are unsupported"
    return { untouched with transparent := true }
  if code.startsWith "." && directive code then
    return untouched
  if code.endsWith ":" then
    let name := (code.dropEnd 1).toString
    if symbol name || (name.toList.all Char.isDigit && !name.isEmpty) then
      return untouched
  let op := (code.takeWhile (fun c : Char => !c.isWhitespace)).toString
  let operands := trim (code.drop op.length).toString
  if let some instr := parseInstr op operands then
    let suffix := (raw.drop codeStart.length).toString
    let cr := if raw.endsWith "\r" then "\r" else ""
    let comment := if suffix.isEmpty then cr
      else (raw.takeWhile Char.isWhitespace).toString ++ suffix
    return { original := raw, instruction := some instr, comment }
  if opaqueInstruction op operands then
    return untouched
  else
    throw s!"unsupported GAS line: {code}"

structure Finding where
  rule : Rule
  first : Nat
  last : Nat
  removed : List Nat

private structure Search where
  pending : List (Nat × Instr) := []
  findings : Array Finding := #[]
  deleted : Std.HashSet Nat := {}

private def Search.record (search : Search) (change : Finding) : Search :=
  { search with findings := search.findings.push change,
                deleted := change.removed.foldl (·.insert ·) search.deleted }

private def visit (current : Nat) (instr : Instr) (search : Search) :
    List (Nat × Instr) → Search
  | [] => { search with pending := [(current, instr)] }
  | (earlier, prev) :: rest =>
    match pair prev instr with
    | none => { search with pending := (current, instr) :: (earlier, prev) :: rest }
    | some rewrite =>
      let found removed : Finding := ⟨rewrite.rule, earlier + 1, current + 1, removed⟩
      match rewrite.retain with
      | .neither =>
        { search.record (found [earlier, current]) with pending := rest }
      | .first =>
        { search.record (found [current]) with pending := (earlier, prev) :: rest }
      | .second =>
        visit current instr (search.record (found [earlier])) rest

structure Result where
  output : String
  findings : Array Finding
  removed : Nat

def optimize (text : String) : Except String Result := do
  let mut lines := #[]
  let mut search : Search := {}
  for raw in text.splitOn "\n" do
    let index := lines.size
    let line ← (parseLine raw).mapError fun err => s!"{index + 1}: {err}"
    lines := lines.push line
    if let some instr := line.instruction then
      if let some rewrite := single instr then
        search := search.record ⟨rewrite.rule, index + 1, index + 1, [index]⟩
      else
        search := visit index instr search search.pending
    else if !line.transparent then
      search := { search with pending := [] }
  let mut output := #[]
  for index in [:lines.size] do
    let line := lines[index]!
    if !search.deleted.contains index then
      output := output.push line.original
    else if !(trim line.comment).isEmpty then
      output := output.push line.comment
  return ⟨"\n".intercalate output.toList, search.findings, search.deleted.size⟩

end AsmrOpt
