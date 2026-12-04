import AsmrOpt.Model

namespace AsmrOpt

theorem dropSelfMov64 (r : Reg) (s : State) :
    run [.mov .w64 r r] s = run [] s := by
  simp [run, step, moveValue]

theorem dropDuplicateMov (w : Width) (src dst : Reg) (s : State) :
    run [.mov w src dst, .mov w src dst] s = run [.mov w src dst] s := by
  by_cases h : src = dst
  · subst src
    simp [run, step, moveValue_idempotent]
  · simp [run, step, h]

theorem dropOverwrittenMov (w₁ w₂ : Width) (src₁ src₂ dst : Reg) (h : src₂ ≠ dst) (s : State) :
    run [.mov w₁ src₁ dst, .mov w₂ src₂ dst] s = run [.mov w₂ src₂ dst] s := by
  simp [run, step, h]

theorem dropCopyBack64 (src dst : Reg) (h : src ≠ dst) (s : State) :
    run [.mov .w64 src dst, .mov .w64 dst src] s = run [.mov .w64 src dst] s := by
  let copied := write s dst (s.gpr src)
  change write copied src (copied.gpr dst) = copied
  have same : copied.gpr dst = copied.gpr src := by simp [copied, h]
  rw [same, write_self]

theorem dropDoubleNot64 (r : Reg) (s : State) :
    run [.complement r, .complement r] s = run [] s := by
  simp [run, step]

theorem dropDoubleBswap64 (r : Reg) (s : State) :
    run [.bswap r, .bswap r] s = run [] s := by
  simp [run, step, reverseBytes_involutive]

theorem dropZeroLea64 (r : Reg) (disp : Disp32) (zero : disp.val = 0) (s : State) :
    run [.lea r r disp] s = run [] s := by
  simp [run, step, zero]

theorem fuseLea64 (src dst : Reg) (a b : Disp32) (fits : FitsDisp32 (a.val + b.val))
    (s : State) :
    run [.lea src dst a, .lea dst dst b] s = run [.lea src dst ⟨a.val + b.val, fits⟩] s := by
  simp [run, step, BitVec.ofInt_add, BitVec.add_assoc]

theorem fuseMovLea64 (src dst : Reg) (disp : Disp32) (s : State) :
    run [.mov .w64 src dst, .lea dst dst disp] s = run [.lea src dst disp] s := by
  simp [run, step, moveValue]

private theorem copyInvolution (f : BitVec 64 → BitVec 64) (inv : ∀ x, f (f x) = x)
    (src dst : Reg) (h : src ≠ dst) (s : State) :
    let changed := write s src (f (s.gpr src))
    let copied := write changed dst (changed.gpr src)
    let straight := write s dst (s.gpr src)
    write copied src (f (copied.gpr src)) = write straight dst (f (straight.gpr dst)) := by
  simp only [read_write_same, read_write_other _ _ _ _ h, inv, write_overwrite]
  rw [write_commute _ dst src _ _ (Ne.symm h), write_overwrite, write_self]

theorem moveNotToDestination64 (src dst : Reg) (h : src ≠ dst) (s : State) :
    run [.complement src, .mov .w64 src dst, .complement src] s =
      run [.mov .w64 src dst, .complement dst] s := by
  simpa [run, step, moveValue] using
    copyInvolution (~~~·) (fun _ => BitVec.not_not) src dst h s

theorem moveBswapToDestination64 (src dst : Reg) (h : src ≠ dst) (s : State) :
    run [.bswap src, .mov .w64 src dst, .bswap src] s =
      run [.mov .w64 src dst, .bswap dst] s := by
  simpa [run, step, moveValue] using
    copyInvolution reverseBytes reverseBytes_involutive src dst h s

inductive Rule where
  | selfMov64 | duplicateMov | overwrittenMov | copyBack64 | doubleNot64 | doubleBswap64
  | zeroLea64 | lea64 | movLea64 | notCopy64 | bswapCopy64

def Rule.theoremName : Rule → String
  | .selfMov64 => "dropSelfMov64"
  | .duplicateMov => "dropDuplicateMov"
  | .overwrittenMov => "dropOverwrittenMov"
  | .copyBack64 => "dropCopyBack64"
  | .doubleNot64 => "dropDoubleNot64"
  | .doubleBswap64 => "dropDoubleBswap64"
  | .zeroLea64 => "dropZeroLea64"
  | .lea64 => "fuseLea64"
  | .movLea64 => "fuseMovLea64"
  | .notCopy64 => "moveNotToDestination64"
  | .bswapCopy64 => "moveBswapToDestination64"

def Rule.all : List Rule :=
  [.selfMov64, .duplicateMov, .overwrittenMov, .copyBack64, .doubleNot64, .doubleBswap64,
   .zeroLea64, .lea64, .movLea64, .notCopy64, .bswapCopy64]

inductive Retain where
  | neither | first | second | replaceSecond (instruction : Instr)

def Retain.code (a b : Instr) : Retain → List Instr
  | .neither => []
  | .first => [a]
  | .second => [b]
  | .replaceSecond instruction => [instruction]

structure PairRewrite (a b : Instr) where
  rule : Rule
  retain : Retain
  sound : ∀ s, run [a, b] s = run (retain.code a b) s

theorem PairRewrite.fewer {a b : Instr} (p : PairRewrite a b) :
    (p.retain.code a b).length < [a, b].length := by
  cases p.retain <;> simp [Retain.code]

theorem PairRewrite.inContext {a b : Instr} (p : PairRewrite a b)
    (before after : List Instr) (s : State) :
    run (before ++ [a, b] ++ after) s = run (before ++ p.retain.code a b ++ after) s := by
  simp only [run_append, p.sound]

structure SingleRewrite (i : Instr) where
  rule : Rule
  sound : ∀ s, run [i] s = run [] s

def single (i : Instr) : Option (SingleRewrite i) :=
  match i with
  | .mov .w64 src dst =>
    if equal : src = dst then some ⟨.selfMov64, fun s => equal ▸ dropSelfMov64 src s⟩ else none
  | .lea src dst disp =>
    if same : src = dst ∧ disp.val = 0 then
      some ⟨.zeroLea64, by
        obtain ⟨rfl, zero⟩ := same
        exact dropZeroLea64 _ disp zero⟩
    else none
  | _ => none

def pair (first second : Instr) : Option (PairRewrite first second) :=
  match first, second with
  | .mov w₁ src₁ dst₁, .mov w₂ src₂ dst₂ =>
    if sameDst : dst₁ = dst₂ then
      if sameCopy : w₁ = w₂ ∧ src₁ = src₂ then
        some ⟨.duplicateMov, .first, by
          obtain ⟨rfl, rfl⟩ := sameCopy
          subst dst₂
          exact dropDuplicateMov w₁ src₁ dst₁⟩
      else if independent : src₂ ≠ dst₂ then
        some ⟨.overwrittenMov, .second, by
          subst dst₂
          exact dropOverwrittenMov w₁ w₂ src₁ src₂ dst₁ independent⟩
      else none
    else if copyBack : w₁ = .w64 ∧ w₂ = .w64 ∧ src₂ = dst₁ ∧ src₁ = dst₂ then
      some ⟨.copyBack64, .first, by
        obtain ⟨rfl, rfl, rfl, rfl⟩ := copyBack
        exact dropCopyBack64 _ _ (Ne.symm sameDst)⟩
    else none
  | .complement a, .complement b =>
    if equal : a = b then some ⟨.doubleNot64, .neither, by
      subst b
      exact dropDoubleNot64 a⟩ else none
  | .bswap a, .bswap b =>
    if equal : a = b then some ⟨.doubleBswap64, .neither, by
      subst b
      exact dropDoubleBswap64 a⟩ else none
  | .lea src dst a, .lea base out b =>
    if same : base = dst ∧ out = dst then
      if fits : FitsDisp32 (a.val + b.val) then
        some ⟨.lea64, .replaceSecond (.lea src dst ⟨a.val + b.val, fits⟩), by
          obtain ⟨_, _⟩ := same
          subst base out
          exact fuseLea64 src dst a b fits⟩
      else none
    else none
  | .mov .w64 src dst, .lea base out disp =>
    if same : base = dst ∧ out = dst then
      some ⟨.movLea64, .replaceSecond (.lea src dst disp), by
        obtain ⟨_, _⟩ := same
        subst base out
        exact fuseMovLea64 src dst disp⟩
    else none
  | _, _ => none

/-- Drop the first instruction, keep the middle one, and replace the last. -/
structure TripleRewrite (a b c : Instr) where
  rule : Rule
  last : Instr
  sound : ∀ s, run [a, b, c] s = run [b, last] s

theorem TripleRewrite.fewer {a b c : Instr} (p : TripleRewrite a b c) :
    [b, p.last].length < [a, b, c].length := by simp

theorem TripleRewrite.inContext {a b c : Instr} (p : TripleRewrite a b c)
    (before after : List Instr) (s : State) :
    run (before ++ [a, b, c] ++ after) s = run (before ++ [b, p.last] ++ after) s := by
  simp only [run_append, p.sound]

def triple (first middle last : Instr) : Option (TripleRewrite first middle last) :=
  match first, middle, last with
  | .complement a, .mov .w64 src dst, .complement b =>
    if operands : a = src ∧ b = src ∧ src ≠ dst then
      some ⟨.notCopy64, .complement dst, by
        obtain ⟨_, _, h⟩ := operands
        subst a b
        exact moveNotToDestination64 src dst h⟩
    else none
  | .bswap a, .mov .w64 src dst, .bswap b =>
    if operands : a = src ∧ b = src ∧ src ≠ dst then
      some ⟨.bswapCopy64, .bswap dst, by
        obtain ⟨_, _, h⟩ := operands
        subst a b
        exact moveBswapToDestination64 src dst h⟩
    else none
  | _, _, _ => none

end AsmrOpt
