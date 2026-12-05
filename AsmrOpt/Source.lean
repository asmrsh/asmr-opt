import AsmrOpt.Stack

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

private def parseDisp (raw : String) : Option Disp32 := do
  let token := trim raw
  let n ← if token.isEmpty then some 0 else token.toInt?
  -- GAS interprets decimal-looking numbers with leading zeroes as octal.
  if token.isEmpty || token == toString n then
    if valid : FitsDisp32 n then some ⟨n, valid⟩ else none
  else none

private def parseInstr (op operands : String) : Option Instr := do
  match op.toLower with
  | "xchgq" | "xchg" =>
    let [a, b] := operands.splitOn "," | none
    return .exchange (← parseReg .w64 a) (← parseReg .w64 b)
  | "movq" | "movl" | "mov" =>
    let [src, dst] := operands.splitOn "," | none
    let move width := do return Instr.mov width (← parseReg width src) (← parseReg width dst)
    match op.toLower with
    | "movq" => move .w64
    | "movl" => move .w32
    | _ => move .w64 <|> move .w32
  | "leaq" | "lea" =>
    let [address, dst] := operands.splitOn "," | none
    let [offset, base] := (trim address).splitOn "(" | none
    unless base.endsWith ")" do none
    let base := (base.dropEnd 1).toString
    let disp ← parseDisp offset
    if (trim base).toLower == "%rsp" && (trim dst).toLower == "%rsp" then
      return .stackAdjust disp
    return .lea (← parseReg .w64 base) (← parseReg .w64 dst) disp
  | "pushq" => return .push (← parseReg .w64 operands)
  | "popq" => return .pop (← parseReg .w64 operands)
  | "notq" | "not" => return .complement (← parseReg .w64 operands)
  | "bswapq" | "bswap" => return .bswap (← parseReg .w64 operands)
  | _ => none

private def formatReg (width : Width) (reg : Reg) : String :=
  match regNames.find? (fun (r, _, _) => decide (reg = r)) with
  | some (_, q, l) => match width with | .w64 => q | .w32 => l
  | none => match width with | .w64 => "%rsp" | .w32 => "%esp"

def formatInstr : Instr → String
  | .mov .w64 src dst => s!"movq {formatReg .w64 src}, {formatReg .w64 dst}"
  | .mov .w32 src dst => s!"movl {formatReg .w32 src}, {formatReg .w32 dst}"
  | .complement reg => s!"notq {formatReg .w64 reg}"
  | .bswap reg => s!"bswapq {formatReg .w64 reg}"
  | .exchange a b => s!"xchgq {formatReg .w64 a}, {formatReg .w64 b}"
  | .lea base dst disp =>
    let offset := if disp.val == 0 then "" else toString disp.val
    s!"leaq {offset}({formatReg .w64 base}), {formatReg .w64 dst}"
  | .stackAdjust disp => s!"leaq {disp.val}(%rsp), %rsp"
  | .push reg => s!"pushq {formatReg .w64 reg}"
  | .pop reg => s!"popq {formatReg .w64 reg}"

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
  privateStack : Bool := false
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
    let privateStack := match instr with
      | .push _ => trim suffix == "# asmr-opt: private-stack"
      | _ => false
    return { original := raw, instruction := some instr, comment, privateStack }
  if opaqueInstruction op operands then
    return untouched
  else
    throw s!"unsupported GAS line: {code}"

def parseSource (text : String) : Except String (Array SourceLine) := do
  let mut lines := #[]
  for raw in text.splitOn "\n" do
    let line ← (parseLine raw).mapError fun err => s!"{lines.size + 1}: {err}"
    lines := lines.push line
  return lines

private def maskBlockComments : Bool → Bool → List Char → List Char → String × Bool
  | inside, _, acc, [] => (String.ofList acc.reverse, inside)
  | true, _, acc, '*' :: '/' :: rest => maskBlockComments false false (' ' :: ' ' :: acc) rest
  | true, _, acc, _ :: rest => maskBlockComments true false (' ' :: acc) rest
  | false, false, acc, '/' :: '*' :: rest => maskBlockComments true false (' ' :: ' ' :: acc) rest
  | false, true, acc, '\\' :: escaped :: rest =>
    maskBlockComments false true (escaped :: '\\' :: acc) rest
  | false, quoted, acc, '"' :: rest => maskBlockComments false (!quoted) ('"' :: acc) rest
  | false, false, acc, '#' :: rest => (String.ofList (acc.reverse ++ '#' :: rest), false)
  | false, quoted, acc, c :: rest => maskBlockComments false quoted (c :: acc) rest

/-- Read-only audit of literal AT&T instructions in files that need an external assembly context. -/
def parseFragments (text : String) : Except String (Array SourceLine) := do
  let mut lines := #[]
  let mut insideComment := false
  let mut mode64 := true
  let mut att := true
  let mut macroDepth := 0
  for sourceLine in text.splitOn "\n" do
    let (raw, stillInside) := maskBlockComments insideComment false [] sourceLine.toList
    insideComment := stillInside
    let code := trim (raw.takeWhile (· != '#')).toString
    let directive := (words code).headD ""
    if macroDepth == 0 then
      match directive with
      | ".code64" => mode64 := true
      | ".code32" | ".code16" | ".code16gcc" => mode64 := false
      | ".att_syntax" => att := true
      | ".intel_syntax" => att := false
      | _ => pure ()
    if [".macro", ".irp", ".irpc", ".rept"].contains directive then
      macroDepth := macroDepth + 1
    else if directive == ".endm" || directive == ".endr" then
      macroDepth := macroDepth - 1
    let boundary : SourceLine := { original := raw }
    if macroDepth > 0 || !mode64 || !att || directive == ".endm" || directive == ".endr" ||
        (trim raw).startsWith "#" && !(trim raw).startsWith "# " then
      lines := lines.push boundary
    else
      lines := lines.push ((parseLine raw).toOption.getD boundary)
  return lines

structure Finding where
  rule : Rule
  first : Nat
  last : Nat
  removed : List Nat
  stackBytes : Nat := 0

private structure Search where
  pending : List (Nat × Instr) := []
  findings : Array Finding := #[]
  deleted : Std.HashSet Nat := {}
  replacements : Std.HashMap Nat Instr := {}
  privatePushes : Std.HashSet Nat := {}

private def Search.record (search : Search) (change : Finding) : Search :=
  { search with findings := search.findings.push change,
                deleted := change.removed.foldl (·.insert ·) search.deleted }

private def locateFrame (inside : List (Nat × Instr)) :
    List (Nat × Instr) → Option (Nat × Disp32 × List (Nat × Instr) × List (Nat × Instr))
  | [] => none
  | (index, .stackAdjust enter) :: prior => some (index, enter, inside, prior)
  | entry :: prior => locateFrame (entry :: inside) prior

private def visit (current : Nat) (instr : Instr) (initial : Search) (allowXchg : Bool) : Search := Id.run do
  -- Replay changed instructions so a new match can consume the rewritten suffix.
  -- A rewrite reduces the combined queue and stack length.
  let mut queue := [(current, instr)]
  let mut search := initial
  while let (current, instr) :: rest := queue do
    queue := rest
    if let .stackAdjust leave := instr then
      if leave.val > 0 then
        if let some (earlier, enter, inside, prior) := locateFrame [] search.pending then
          if (stackFrame enter leave (inside.map Prod.snd)).isSome then
            let found := ⟨.emptyStackFrame64, earlier + 1, current + 1, [earlier, current],
                          leave.val.toNat⟩
            search := { search.record found with pending := prior }
            queue := inside ++ queue
            continue
    if let (earlier, prev) :: prior := search.pending then
      if search.privatePushes.contains earlier then
        if let some rewrite := privatePushPop prev instr then
          let found := ⟨.privateStackPushPop64, earlier + 1, current + 1, [earlier], 8⟩
          search := { search.record found with
                      pending := prior
                      replacements := search.replacements.insert current rewrite.replacement }
          queue := (current, rewrite.replacement) :: queue
          continue
    if let some rewrite := single instr then
      search := search.record ⟨rewrite.rule, current + 1, current + 1, [current], 0⟩
      continue
    if let (middle, mid) :: (earlier, prev) :: prior := search.pending then
      if let some rewrite := triple prev mid instr allowXchg then
        let found removed : Finding := ⟨rewrite.rule, earlier + 1, current + 1, removed, 0⟩
        match rewrite.output with
        | .replaceLast replacement =>
          search := { search.record (found [earlier, middle]) with
                      pending := prior
                      replacements := search.replacements.insert current replacement }
          queue := (current, replacement) :: queue
        | .keepMiddle replacement =>
          search := { search.record (found [earlier]) with
                      pending := prior
                      replacements := search.replacements.insert current replacement }
          queue := (middle, mid) :: (current, replacement) :: queue
        | .keepFirst replacement =>
          search := { search.record (found [middle]) with
                      pending := (earlier, prev) :: prior
                      replacements := search.replacements.insert current replacement }
          queue := (current, replacement) :: queue
        | .dropLast =>
          search := search.record (found [current])
        continue
    if let (earlier, prev) :: prior := search.pending then
      if let some rewrite := pair prev instr then
        let found removed : Finding := ⟨rewrite.rule, earlier + 1, current + 1, removed, 0⟩
        match rewrite.retain with
        | .neither =>
          search := { search.record (found [earlier, current]) with pending := prior }
        | .first =>
          search := search.record (found [current])
        | .second =>
          search := { search.record (found [earlier]) with pending := prior }
          queue := (current, instr) :: queue
        | .replaceSecond replacement =>
          search := { search.record (found [earlier]) with
                      pending := prior
                      replacements := search.replacements.insert current replacement }
          queue := (current, replacement) :: queue
        continue
    search := { search with pending := (current, instr) :: search.pending }
  return search

private def renderReplacement (line : SourceLine) (instr : Instr) : String :=
  let indent := (line.original.takeWhile (fun c => c == ' ' || c == '\t')).toString
  let suffix := (line.original.dropWhile (· != '#')).toString
  let ending := if !suffix.isEmpty then " " ++ suffix
    else if line.original.endsWith "\r" then "\r" else ""
  indent ++ formatInstr instr ++ ending

structure Result where
  output : String
  findings : Array Finding
  removed : Nat

def optimize (text : String) (allowXchg : Bool := false) : Except String Result := do
  let lines ← parseSource text
  let mut search : Search := {}
  for index in [:lines.size] do
    let line := lines[index]!
    if let some instr := line.instruction then
      if line.privateStack then
        search := { search with privatePushes := search.privatePushes.insert index }
      search := visit index instr search allowXchg
    else if !line.transparent then
      search := { search with pending := [] }
  let mut output := #[]
  for index in [:lines.size] do
    let line := lines[index]!
    if !search.deleted.contains index then
      let rewritten := (search.replacements[index]?).map (renderReplacement line)
      output := output.push (rewritten.getD line.original)
    else if !(trim line.comment).isEmpty then
      output := output.push line.comment
  return ⟨"\n".intercalate output.toList, search.findings, search.deleted.size⟩

end AsmrOpt
