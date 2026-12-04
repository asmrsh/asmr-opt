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

private def windowPool (before : List Instr) : Option (List Reg × Array Instr) :=
  let regs := (before.flatMap operands).eraseDups
  if regs.length > 3 || !before.all supported then none
  else some (regs, (instructions regs (displacementPool before)).toArray)

/-- Exhaustively try length 0, 1 and 2 in the finite operand pool of one window. -/
def search (before : List Instr) : Option (CertifiedRewrite before) := Id.run do
  let some (_, pool) := windowPool before | return none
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

private def windowAt (block : Array (Nat × Instr)) (start length : Nat) : Option Window := do
  let (first, _) ← block[start]?
  let (last, _) ← block[start + length - 1]?
  let code := (block.extract start (start + length)).toList.map Prod.snd
  let (regs, pool) ← windowPool code
  return ⟨first, last, code, regs, pool⟩

def Window.candidateCount (window : Window) : Nat :=
  let count := window.pool.size
  1 + count + if window.before.length > 2 then count * count else 0

private def Window.candidate (window : Window) (id : Nat) : Option (List Instr) := do
  if id == 0 then return []
  let count := window.pool.size
  if id ≤ count then return [← window.pool[id - 1]?]
  if window.before.length ≤ 2 then none else
    let pair := id - count - 1
    return [← window.pool[pair / count]?, ← window.pool[pair % count]?]

private def certifyWindow (window : Window) (ids : List Nat) : Option Finding := Id.run do
  match h : Symbolic.signature window.before with
  | none => return none
  | some fingerprint =>
    for id in ids do
      let some candidate := window.candidate id | continue
      if let some rewrite := accept window.before candidate fingerprint h then
        return some ⟨window.first, window.last, window.before, rewrite⟩
    return none

private structure BatchState where
  windows : Array Window := #[]
  found : Array Finding := #[]
  last : Nat := 0

private def flushBatch (state : BatchState)
    (filter : Array Window → IO (Array (List Nat))) : IO BatchState := do
  if state.windows.isEmpty then return state
  let candidates ← filter state.windows
  unless candidates.size == state.windows.size do
    throw <| IO.userError "candidate filter returned the wrong number of windows"
  let mut found := state.found
  let mut last := state.last
  for (window, ids) in state.windows.zip candidates do
    if window.first > last then
      if let some hit := certifyWindow window ids then
        found := found.push hit
        last := hit.last
  return ⟨#[], found, last⟩

/-- Batch filters may suggest candidates. Only a successful Lean check emits a finding. -/
def scanBatched (lines : Array SourceLine)
    (filter : Array Window → IO (Array (List Nat))) : IO (Array Finding) := do
  let mut state : BatchState := {}
  let mut block := #[]
  for index in [:lines.size + 1] do
    if let some line := lines[index]? then
      if let some instr := line.instruction then
        if supported instr then
          block := block.push (index + 1, instr)
          continue
      if line.transparent then continue
    for start in [:block.size - 1] do
      for length in [4, 3, 2] do
        if let some window := windowAt block start length then
          state := { state with windows := state.windows.push window }
          if state.windows.size == 256 then
            state ← flushBatch state filter
    block := #[]
  state ← flushBatch state filter
  return state.found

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

def Finding.certificate (finding : Finding) (file : String) (number : Nat) : String :=
  let replacement := finding.rewrite.after
  let summary := if replacement.isEmpty then "-- replacement: empty\n" else
    "-- replacement:\n" ++ String.join (replacement.map fun i => "--   " ++ formatInstr i ++ "\n")
  s!"-- {repr file}:{finding.first}-{finding.last}\n" ++ summary ++
    s!"theorem rewrite_{number} (s : State) :\n" ++
    s!"    run {codeTerm finding.before} s =\n" ++
    s!"      run {codeTerm replacement} s := by\n" ++
    "  exact Symbolic.equivalent_of_signature _ _ (by decide) (by decide) s\n\n"

end Discovery
end AsmrOpt
