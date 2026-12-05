import AsmrOpt.Source

namespace AsmrOpt.Algorithm

/-- Mathematical recurrence using the unsigned counter as a natural number. -/
private def addLoop (x : BitVec 64) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n + 1, acc => addLoop x n (acc + x)

private theorem toNatNonzero (x : BitVec 64) (nonzero : x ≠ 0) : x.toNat ≠ 0 := by
  intro zero
  apply nonzero
  exact BitVec.toNat_eq.mpr (by simpa using zero)

theorem decrementCounter (count : BitVec 64) (nonzero : count ≠ 0) :
    (count - 1).toNat = count.toNat - 1 := by
  have positive := toNatNonzero count nonzero
  apply BitVec.toNat_sub_of_le
  change 1 ≤ count.toNat
  omega

private theorem counterDecreases (count : BitVec 64) (nonzero : count ≠ 0) :
    (count - 1).toNat < count.toNat := by
  rw [decrementCounter count nonzero]
  have positive := toNatNonzero count nonzero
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
    | zero => exact False.elim (toNatNonzero count nonzero h)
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

private def returnFrom (scratch : List Reg) (s : State) : Return :=
  ⟨s.gpr .rax, (fun r => if r = .rax ∨ r ∈ scratch then none else some (s.gpr r)), s.memory⟩

@[simp] private theorem returnFrom_write_scratch (s : State) (r : Reg) (n : BitVec 64)
    {scratch : List Reg} (different : .rax ≠ r) (clobbered : r ∈ scratch) :
    returnFrom scratch (write s r n) = returnFrom scratch s := by
  simp only [returnFrom, Return.mk.injEq, write, different, ite_false, and_true, true_and]
  funext q
  by_cases h : q = .rax ∨ q ∈ scratch
  · simp [h]
  · simp [show q ≠ r from fun eq => h (.inr (eq.symm ▸ clobbered))]

def repeatedAdd (s : State) : Return :=
  let value := runLoop (s.gpr .rdi) (s.gpr .rsi) 0
  returnFrom [.rsi] (write (write s .rax value) .rsi 0)

def multiply (s : State) : Return :=
  returnFrom [.rsi] (write s .rax (s.gpr .rdi * s.gpr .rsi))

theorem repeatedAddToMultiply (s : State) : repeatedAdd s = multiply s := by
  simp [repeatedAdd, multiply, runLoop_eq_addLoop, addLoop_eq, show Reg.rax ≠ .rsi by decide]

theorem multiplyToRepeatedAdd (s : State) : multiply s = repeatedAdd s :=
  (repeatedAddToMultiply s).symm

def repeatedAddInstructions (n : Nat) : Nat := 4 + 3 * n

theorem multiplyFewerInstructions (n : Nat) : 3 < repeatedAddInstructions n := by
  unfold repeatedAddInstructions
  omega

private theorem shiftDecreases (x : BitVec 64) (nonzero : x ≠ 0) :
    (x >>> (1 : Nat)).toNat < x.toNat := by
  have := toNatNonzero x nonzero
  simp [Nat.shiftRight_eq_div_pow]
  omega

/-- The shift loop is entered only for nonzero inputs. -/
private def trailingLoop (x acc : BitVec 64) : BitVec 64 :=
  if x = 0 ∨ x.getLsbD 0 then acc
  else trailingLoop (x >>> (1 : Nat)) (acc + 1)
termination_by x.toNat
decreasing_by exact shiftDecreases x (fun zero => (by assumption : ¬ (_ ∨ _)) (.inl zero))

private theorem trailingLoop_at (x : BitVec 64) (nonzero : x ≠ 0) (index : Nat)
    (bound : index ≤ x.ctz.toNat) :
    trailingLoop (x >>> index) (BitVec.ofNat 64 index) = x.ctz := by
  have set := BitVec.getLsbD_true_ctz_of_ne_zero nonzero
  have remaining : x >>> index ≠ 0 := by
    intro zero
    have bit := congrArg (fun v : BitVec 64 => v.getLsbD (x.ctz.toNat - index)) zero
    simp [show index + (x.ctz.toNat - index) = x.ctz.toNat by omega, set] at bit
  rw [trailingLoop]
  by_cases last : index = x.ctz.toNat
  · subst index
    simp [set]
  · have low := BitVec.getLsbD_false_of_lt_ctz (x := x) (i := index) (by omega)
    simp only [remaining, BitVec.getLsbD_ushiftRight, Nat.add_zero, low, Bool.false_eq_true,
      or_self, ite_false]
    change trailingLoop ((x >>> index) >>> (1 : Nat))
      (BitVec.ofNat 64 index + BitVec.ofNat 64 1) = x.ctz
    rw [← BitVec.shiftRight_add, ← BitVec.ofNat_add]
    exact trailingLoop_at x nonzero (index + 1) (by omega)
termination_by x.ctz.toNat - index
decreasing_by omega

def trailingZerosLoop (s : State) : Return :=
  let x := s.gpr .rdi
  let value := if x = 0 then 64 else trailingLoop x 0
  returnFrom [.rdi] (write s .rax value)

/-- BSF leaves its destination undefined for zero; CMOVZ overwrites it in that case. -/
def trailingZerosBsf (s : State) (undefinedDestination : BitVec 64) : Return :=
  let x := s.gpr .rdi
  let bsf := if x = 0 then undefinedDestination else x.ctz
  let result := write (write s .rax bsf) .rdi 64
  returnFrom [.rdi] (if x = 0 then write result .rax (result.gpr .rdi) else result)

theorem trailingLoopToBsf (s : State) (undefinedDestination : BitVec 64) :
    trailingZerosLoop s = trailingZerosBsf s undefinedDestination := by
  unfold trailingZerosLoop trailingZerosBsf
  by_cases h : s.gpr .rdi = 0
  · simp only [h, ite_true, read_write_same]
    rw [write_commute s .rax .rdi _ _ (by decide), write_overwrite,
      ← write_commute s .rax .rdi _ _ (by decide)]
    simp [show Reg.rax ≠ .rdi by decide]
  · have eq := trailingLoop_at _ h 0 (Nat.zero_le _)
    simp_all [show Reg.rax ≠ .rdi by decide]

theorem bsfToTrailingLoop (s : State) (undefinedDestination : BitVec 64) :
    trailingZerosBsf s undefinedDestination = trailingZerosLoop s :=
  (trailingLoopToBsf s undefinedDestination).symm

/-- SHR supplies the discarded bit to ADC through CF. The following TEST controls the loop. -/
private def populationLoop (x acc : BitVec 64) : BitVec 64 :=
  if _zero : x = 0 then acc
  else populationLoop (x >>> (1 : Nat)) (acc + BitVec.ofNat 64 (x.getLsbD 0).toNat)
termination_by x.toNat
decreasing_by exact shiftDecreases x _zero

private theorem cpopRec_shift (x : BitVec 64) (n acc : Nat) :
    x.cpopNatRec (n + 1) acc =
      (x >>> (1 : Nat)).cpopNatRec n (acc + (x.getLsbD 0).toNat) := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [BitVec.cpopNatRec_succ, ih, BitVec.cpopNatRec_succ, BitVec.getLsbD_ushiftRight,
      Nat.add_comm 1 n, Nat.add_right_comm]

private theorem cpop_shift (x : BitVec 64) :
    x.cpop = (x >>> (1 : Nat)).cpop + BitVec.ofNat 64 (x.getLsbD 0).toNat := by
  have top : (x >>> (1 : Nat)).getLsbD 63 = false := by simp
  simp only [BitVec.cpop]
  rw [cpopRec_shift (n := 63),
    BitVec.cpopNatRec_succ (n := 63), top]
  simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_add]
  rw [BitVec.cpopNatRec_eq, BitVec.ofNat_add]

private theorem populationLoop_eq (x acc : BitVec 64) :
    populationLoop x acc = acc + x.cpop := by
  rw [populationLoop]
  split
  · simp_all
  · rw [populationLoop_eq, cpop_shift x, BitVec.add_assoc, BitVec.add_comm
      (BitVec.ofNat 64 (x.getLsbD 0).toNat)]
termination_by x.toNat
decreasing_by exact shiftDecreases x (by assumption)

def populationCountLoop (s : State) : Return :=
  returnFrom [.rdi] (write (write s .rax (populationLoop (s.gpr .rdi) 0)) .rdi 0)

def populationCountPopcnt (s : State) : Return :=
  returnFrom [.rdi] (write s .rax (s.gpr .rdi).cpop)

theorem populationLoopToPopcnt (s : State) : populationCountLoop s = populationCountPopcnt s := by
  simp [populationCountLoop, populationCountPopcnt, populationLoop_eq, show Reg.rax ≠ .rdi by decide]

theorem popcntToPopulationLoop (s : State) : populationCountPopcnt s = populationCountLoop s :=
  (populationLoopToPopcnt s).symm

private structure Reciprocal where
  divisor : Nat
  preShift : Nat
  multiplier : Nat
  postShift : Nat
  divisorFits : 0 < divisor ∧ divisor < 2 ^ 31
  multiplierFits : multiplier < 2 ^ 64
  shiftsFit : preShift < 64 ∧ postShift < 64

private def reciprocal1000 : Reciprocal :=
  ⟨1000, 3, 2361183241434822607, 4, by decide, by decide, by decide⟩
private def reciprocalMillion : Reciprocal :=
  ⟨1000000, 0, 4835703278458516699, 18, by decide, by decide, by decide⟩

/-- MUL produces a full 128-bit product. Its RDX result is the high half. -/
private def Reciprocal.highProduct (r : Reciprocal) (x : BitVec 64) : Nat :=
  ((x >>> r.preShift).toNat * r.multiplier) / 2 ^ 64

private def Reciprocal.quotient (r : Reciprocal) (x : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (r.highProduct x / 2 ^ r.postShift)

/-- With RDX zero, a nonzero divisor cannot cause a divide exception. -/
theorem divisionQuotientFits (x : BitVec 64) (divisor : Nat) :
    x.toNat / divisor < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt

private theorem reciprocal1000_exact (x : BitVec 64) :
    reciprocal1000.quotient x = BitVec.ofNat 64 (x.toNat / 1000) := by
  unfold Reciprocal.quotient Reciprocal.highProduct
  simp only [reciprocal1000, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul]
  have bound := x.isLt
  let y := x.toNat / 8
  have exactDiv : y * 2361183241434822607 / 2 ^ 68 = y / 125 := by
    apply (Nat.div_eq_iff (by decide)).mpr
    change y / 125 * 2 ^ 68 ≤ y * 2361183241434822607 ∧
      y * 2361183241434822607 ≤ y / 125 * 2 ^ 68 + 2 ^ 68 - 1
    have range : y < 2 ^ 61 := by dsimp [y]; omega
    omega
  exact congrArg (BitVec.ofNat 64) (exactDiv.trans (Nat.div_div_eq_div_mul _ 8 125))

private theorem reciprocalMillion_exact (x : BitVec 64) :
    reciprocalMillion.quotient x = BitVec.ofNat 64 (x.toNat / 1000000) := by
  unfold Reciprocal.quotient Reciprocal.highProduct
  simp only [reciprocalMillion, BitVec.ushiftRight_zero, Nat.div_div_eq_div_mul]
  apply congrArg (BitVec.ofNat 64)
  have bound := x.isLt
  apply (Nat.div_eq_iff (by decide)).mpr
  omega

private def divideUnsigned (divisor : Nat) (s : State) : Return :=
  let x := (s.gpr .rdi).toNat
  let result := write (write s .rcx (BitVec.ofNat 64 divisor)) .rdx (BitVec.ofNat 64 (x % divisor))
  let quotient := BitVec.ofNatLT (x / divisor) (divisionQuotientFits (s.gpr .rdi) divisor)
  returnFrom [.rcx, .rdx] (write result .rax quotient)

private def divideReciprocal (r : Reciprocal) (s : State) : Return :=
  let x := s.gpr .rdi
  let result := write (write s .rcx (BitVec.ofNat 64 r.multiplier)) .rdx
    (BitVec.ofNat 64 (r.highProduct x))
  returnFrom [.rcx, .rdx] (write result .rax (r.quotient x))

private theorem divisionEquivalent (r : Reciprocal)
    (exactQuotient : ∀ x, r.quotient x = BitVec.ofNat 64 (x.toNat / r.divisor)) (s : State) :
    divideUnsigned r.divisor s = divideReciprocal r s := by
  simp only [divideUnsigned, divideReciprocal, exactQuotient, BitVec.ofNatLT_eq_ofNat]
  simp [← write_commute (a := .rax) (b := .rdx) _ _ _ (by decide),
    ← write_commute (a := .rax) (b := .rcx) _ _ _ (by decide),
    show Reg.rax ≠ .rdx by decide, show Reg.rax ≠ .rcx by decide]

theorem divide1000ToMultiplyHigh (s : State) :
    divideUnsigned 1000 s = divideReciprocal reciprocal1000 s :=
  divisionEquivalent reciprocal1000 reciprocal1000_exact s

theorem multiplyHighToDivide1000 (s : State) :
    divideReciprocal reciprocal1000 s = divideUnsigned 1000 s :=
  (divide1000ToMultiplyHigh s).symm

theorem divideMillionToMultiplyHigh (s : State) :
    divideUnsigned 1000000 s = divideReciprocal reciprocalMillion s :=
  divisionEquivalent reciprocalMillion reciprocalMillion_exact s

theorem multiplyHighToDivideMillion (s : State) :
    divideReciprocal reciprocalMillion s = divideUnsigned 1000000 s :=
  (divideMillionToMultiplyHigh s).symm

structure Rewrite where
  marker : String
  before : List String
  after : List String
  forward : Lean.Name
  reverse : Lean.Name
  cost : String
  original : State → Return
  replacement : State → BitVec 64 → Return
  sound : ∀ s dst, original s = replacement s dst

private def divisionRewrite (r : Reciprocal) (forward reverse : Lean.Name)
    (sound : ∀ s, divideUnsigned r.divisor s = divideReciprocal r s) : Rewrite :=
  let after := ["movq %rdi, %rax"] ++
    (if r.preShift == 0 then [] else [s!"shrq ${r.preShift}, %rax"]) ++
    [s!"movabsq ${r.multiplier}, %rcx", "mulq %rcx", "movq %rdx, %rax",
      s!"shrq ${r.postShift}, %rax", "ret"]
  { marker := s!"# asmr-opt: sysv-u64-quotient-{r.divisor}"
    before := ["movq %rdi,%rax", "xorq %rdx,%rdx", s!"movq ${r.divisor},%rcx", "divq %rcx", "ret"]
    after
    forward
    reverse
    cost := s!"5 → {after.length}"
    original := divideUnsigned r.divisor
    replacement := fun s _ => divideReciprocal r s
    sound := fun s _ => sound s }

def rewrites : List Rewrite :=
  [ { marker := "# asmr-opt: sysv-u64-mul"
      before := ["xorl %eax,%eax", "testq %rsi,%rsi", "jz 2f", "1:",
        "addq %rdi,%rax", "decq %rsi", "jnz 1b", "2:", "ret"]
      after := ["movq %rdi, %rax", "imulq %rsi, %rax", "ret"]
      forward := `AsmrOpt.Algorithm.repeatedAddToMultiply
      reverse := `AsmrOpt.Algorithm.multiplyToRepeatedAdd
      cost := "4 + 3*n → 3"
      original := repeatedAdd
      replacement := fun s _ => multiply s
      sound := fun s _ => repeatedAddToMultiply s }
  , { marker := "# asmr-opt: sysv-u64-ctz"
      before := ["movl $64,%eax", "testq %rdi,%rdi", "jz 2f", "xorl %eax,%eax", "1:",
        "testb $1,%dil", "jnz 2f", "shrq $1,%rdi", "incq %rax", "jmp 1b", "2:", "ret"]
      after := ["bsfq %rdi, %rax", "movl $64, %edi", "cmovzq %rdi, %rax", "ret"]
      forward := `AsmrOpt.Algorithm.trailingLoopToBsf
      reverse := `AsmrOpt.Algorithm.bsfToTrailingLoop
      cost := "4 for zero, 7 + 5*ctz(x) otherwise → 4"
      original := trailingZerosLoop
      replacement := trailingZerosBsf
      sound := trailingLoopToBsf }
  , { marker := "# asmr-opt: sysv-u64-popcnt"
      before := ["xorl %eax,%eax", "testq %rdi,%rdi", "jz 2f", "1:",
        "shrq $1,%rdi", "adcq $0,%rax", "testq %rdi,%rdi", "jnz 1b", "2:", "ret"]
      after := ["popcntq %rdi, %rax", "ret"]
      forward := `AsmrOpt.Algorithm.populationLoopToPopcnt
      reverse := `AsmrOpt.Algorithm.popcntToPopulationLoop
      cost := "4 + 4*bit_length(x) → 2"
      original := populationCountLoop
      replacement := fun s _ => populationCountPopcnt s
      sound := fun s _ => populationLoopToPopcnt s }
  , divisionRewrite reciprocal1000 `AsmrOpt.Algorithm.divide1000ToMultiplyHigh
      `AsmrOpt.Algorithm.multiplyHighToDivide1000 divide1000ToMultiplyHigh
  , divisionRewrite reciprocalMillion `AsmrOpt.Algorithm.divideMillionToMultiplyHigh
      `AsmrOpt.Algorithm.multiplyHighToDivideMillion divideMillionToMultiplyHigh ]

structure Finding where
  symbol : String
  first : Nat
  last : Nat
  declaresABI : Bool
  output : String
  rule : Rewrite

private def normalize (line : String) : String :=
  let code := (line.takeWhile (· != '#')).toString
  String.intercalate "," ((code.splitOn ",").map fun part =>
    String.intercalate " " ((part.splitToList Char.isWhitespace).filter (!·.isEmpty)))

/-- Match an entire assembly unit. Its internal numeric labels cannot be external entries. -/
def find (source : String) : Option Finding := do
  let lines := (source.splitOn "\n").toArray
  let maxEntries := 6 + (rewrites.map (·.before.length)).foldl max 0
  let mut entries := #[]
  for index in [:lines.size] do
    let code := normalize lines[index]!
    unless code.isEmpty do
      entries := entries.push (code, index)
      if entries.size > maxEntries then return ← none
  let (".text", _) :: (global, _) :: (kind, _) :: (label, _) :: rest := entries.toList | none
  let [directive, name] := (global.splitToList Char.isWhitespace).filter (!·.isEmpty) | none
  unless directive == ".globl" || directive == ".global" do none
  unless label == name ++ ":" && kind == s!".type {name},@function" do none
  let suffix := [s!".size {name},.-{name}", ".section .note.GNU-stack,\"\",@progbits"]
  let rule ← rewrites.find? fun rule => rest.map Prod.fst == rule.before ++ suffix
  let body := rest.take rule.before.length
  let first := (← body.head?).2
  let last := (← body.getLast?).2
  let declaresABI := lines.any (fun line => trim line == rule.marker)
  let removed := body.map Prod.snd
  let output := lines.toList.zipIdx.flatMap fun (line, index) =>
    if removed.contains index then
      let comment := (line.dropWhile (· != '#')).toString
      let comments := if comment.isEmpty then [] else ["    " ++ comment]
      if index == first then comments ++ rule.after.map ("    " ++ ·) else comments
    else [line]
  return ⟨name, first + 1, last + 1, declaresABI, String.intercalate "\n" output, rule⟩

end AsmrOpt.Algorithm
