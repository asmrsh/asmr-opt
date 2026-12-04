import AsmrOpt.Source

namespace AsmrOpt.Algorithm

/-- Mathematical recurrence using the unsigned counter as a natural number. -/
private def addLoop (x : BitVec 64) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n + 1, acc => addLoop x n (acc + x)

private theorem counterNatNonzero (count : BitVec 64) (nonzero : count ≠ 0) : count.toNat ≠ 0 := by
  intro zero
  apply nonzero
  exact BitVec.toNat_eq.mpr (by simpa using zero)

theorem decrementCounter (count : BitVec 64) (nonzero : count ≠ 0) :
    (count - 1).toNat = count.toNat - 1 := by
  have positive := counterNatNonzero count nonzero
  apply BitVec.toNat_sub_of_le
  change 1 ≤ count.toNat
  omega

private theorem counterDecreases (count : BitVec 64) (nonzero : count ≠ 0) :
    (count - 1).toNat < count.toNat := by
  rw [decrementCounter count nonzero]
  have positive := counterNatNonzero count nonzero
  omega

/-- Project the loop onto RAX, RSI and the zero test supplied by TEST or DEC. -/
private def runLoop (x count acc : BitVec 64) : BitVec 64 :=
  if count = 0 then acc else runLoop x (count - 1) (acc + x)
termination_by count.toNat
decreasing_by exact counterDecreases count (by assumption)

private theorem runLoop_eq_addLoop (x count acc : BitVec 64) :
    runLoop x count acc = addLoop x count.toNat acc := by
  rw [runLoop]
  split
  · rename_i zero
    simp [zero, addLoop]
  · rename_i nonzero
    rw [runLoop_eq_addLoop x (count - 1), decrementCounter count nonzero]
    cases h : count.toNat with
    | zero => exact False.elim (counterNatNonzero count nonzero h)
    | succ n => rfl
termination_by count.toNat
decreasing_by exact counterDecreases count (by assumption)

theorem addLoop_eq (x : BitVec 64) (n : Nat) (acc : BitVec 64) :
    addLoop x n acc = acc + x * BitVec.ofNat 64 n := by
  induction n generalizing acc with
  | zero => simp [addLoop]
  | succ n ih =>
    rw [addLoop, ih, BitVec.ofNat_add, BitVec.mul_add]
    simp only [BitVec.mul_one]
    rw [BitVec.add_assoc, BitVec.add_comm x]

/-- The part of the SysV call result specified by this pure function. -/
structure Return where
  value : BitVec 64
  preserved : Reg → Option (BitVec 64)
  memory : BitVec 64 → BitVec 8

private def returnFrom (s : State) : Return :=
  ⟨s.gpr .rax, (fun r => match r with
    | .rax | .rsi => none
    | _ => some (s.gpr r)), s.memory⟩

private theorem returnFrom_write_counter (s : State) (n : BitVec 64) :
    returnFrom (write s .rsi n) = returnFrom s := by
  simp only [returnFrom, write, Return.mk.injEq, reduceCtorEq, ite_false, true_and, and_true]
  funext r
  cases r <;> rfl

def repeatedAdd (s : State) : Return :=
  let value := runLoop (s.gpr .rdi) (s.gpr .rsi) 0
  returnFrom (write (write s .rax value) .rsi 0)

def multiply (s : State) : Return :=
  returnFrom (write s .rax (s.gpr .rdi * s.gpr .rsi))

theorem repeatedAddToMultiply (s : State) : repeatedAdd s = multiply s := by
  simp [repeatedAdd, multiply, returnFrom_write_counter, runLoop_eq_addLoop, addLoop_eq]

theorem multiplyToRepeatedAdd (s : State) : multiply s = repeatedAdd s :=
  (repeatedAddToMultiply s).symm

def repeatedAddInstructions (n : Nat) : Nat := 4 + 3 * n

theorem multiplyFewerInstructions (n : Nat) : 3 < repeatedAddInstructions n := by
  unfold repeatedAddInstructions
  omega

structure Finding where
  symbol : String
  first : Nat
  last : Nat
  declaresABI : Bool
  output : String
  sound : ∀ s, repeatedAdd s = multiply s

private def loopBody : List String :=
  ["xorl %eax,%eax", "testq %rsi,%rsi", "jz 2f", "1:",
   "addq %rdi,%rax", "decq %rsi", "jnz 1b", "2:", "ret"]

private def multiplyBody : List String := ["movq %rdi, %rax", "imulq %rsi, %rax", "ret"]

private def normalize (line : String) : String :=
  let code := (line.takeWhile (· != '#')).toString
  String.intercalate "," ((code.splitOn ",").map fun part =>
    String.intercalate " " ((part.splitToList Char.isWhitespace).filter (!·.isEmpty)))

/-- Match an entire assembly unit. Its internal numeric labels cannot be external entries. -/
def find (source : String) : Option Finding := do
  let lines := (source.splitOn "\n").toArray
  let mut entries := #[]
  for index in [:lines.size] do
    let code := normalize lines[index]!
    unless code.isEmpty do
      entries := entries.push (code, index)
      if entries.size > 6 + loopBody.length then return ← none
  let (".text", _) :: (global, _) :: (kind, _) :: (label, _) :: rest := entries.toList | none
  let [directive, name] := (global.splitToList Char.isWhitespace).filter (!·.isEmpty) | none
  unless directive == ".globl" || directive == ".global" do none
  unless label == name ++ ":" && kind == s!".type {name},@function" do none
  let body := rest.take loopBody.length
  unless body.map Prod.fst == loopBody do none
  unless (rest.drop loopBody.length).map Prod.fst ==
      [s!".size {name},.-{name}", ".section .note.GNU-stack,\"\",@progbits"] do none
  let first := (← body.head?).2
  let last := (← body.getLast?).2
  let declaresABI := lines.any (fun line => trim line == "# asmr-opt: sysv-u64-mul")
  let removed := body.map Prod.snd
  let output := lines.toList.zipIdx.flatMap fun (line, index) =>
    if removed.contains index then
      let comment := (line.dropWhile (· != '#')).toString
      let comments := if comment.isEmpty then [] else ["    " ++ comment]
      if index == first then comments ++ multiplyBody.map ("    " ++ ·) else comments
    else [line]
  return ⟨name, first + 1, last + 1, declaresABI, String.intercalate "\n" output, repeatedAddToMultiply⟩

end AsmrOpt.Algorithm
