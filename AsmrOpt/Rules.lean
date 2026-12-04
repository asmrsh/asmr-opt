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

inductive Rule where
  | selfMov64 | duplicateMov | overwrittenMov | copyBack64 | doubleNot64 | doubleBswap64

def Rule.theoremName : Rule → String
  | .selfMov64 => "dropSelfMov64"
  | .duplicateMov => "dropDuplicateMov"
  | .overwrittenMov => "dropOverwrittenMov"
  | .copyBack64 => "dropCopyBack64"
  | .doubleNot64 => "dropDoubleNot64"
  | .doubleBswap64 => "dropDoubleBswap64"

def Rule.all : List Rule :=
  [.selfMov64, .duplicateMov, .overwrittenMov, .copyBack64, .doubleNot64, .doubleBswap64]

inductive Retain where
  | neither | first | second

def Retain.code (a b : Instr) : Retain → List Instr
  | .neither => []
  | .first => [a]
  | .second => [b]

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
  | _, _ => none

end AsmrOpt
