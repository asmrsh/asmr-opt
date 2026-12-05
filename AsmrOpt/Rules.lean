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

theorem dropRepeatedZeroExtend32 (src dst : Reg) (s : State) :
    run [.mov .w32 src dst, .mov .w32 dst dst] s = run [.mov .w32 src dst] s := by
  simp [run, step, moveValue_idempotent]

theorem dropZeroExtend32AfterMove (src dst : Reg) (width : Width) (middleSrc middleDst : Reg)
    (untouched : dst ≠ middleDst) (s : State) :
    run [.mov .w32 src dst, .mov width middleSrc middleDst, .mov .w32 dst dst] s =
      run [.mov .w32 src dst, .mov width middleSrc middleDst] s := by
  let copied := step (.mov .w32 src dst) s
  let moved := step (.mov width middleSrc middleDst) copied
  change write moved dst (moveValue .w32 (moved.gpr dst)) = moved
  have value : moved.gpr dst = moveValue .w32 (s.gpr src) := by
    simp [moved, copied, step, untouched]
  rw [value, moveValue_idempotent, ← value, write_self]

theorem swapCopiesWithTemp64 (a b tmp : Reg) (different : a ≠ b ∧ a ≠ tmp ∧ b ≠ tmp) (s : State) :
    run [.mov .w64 a tmp, .mov .w64 b a, .mov .w64 tmp b] s =
      run [.mov .w64 a tmp, .exchange a b] s := by
  obtain ⟨ab, aTmp, bTmp⟩ := different
  simp only [run, List.foldl_cons, List.foldl_nil, step, moveValue, write, State.mk.injEq, and_true]
  funext r
  by_cases ra : r = a <;> by_cases rb : r = b <;>
    simp_all [swapRegister, Ne.symm ab, Ne.symm aTmp]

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

theorem dropNotAroundBswap64 (r : Reg) (s : State) :
    run [.complement r, .bswap r, .complement r] s = run [.bswap r] s := by
  simp [run, step, reverseBytes_not]

theorem dropBswapAroundNot64 (r : Reg) (s : State) :
    run [.bswap r, .complement r, .bswap r] s = run [.complement r] s := by
  simp [run, step, reverseBytes_not, reverseBytes_involutive]

theorem negateLeaBetweenNot64 (r : Reg) (disp : Disp32) (fits : FitsDisp32 (-disp.val))
    (s : State) :
    run [.complement r, .lea r r disp, .complement r] s =
      run [.lea r r ⟨-disp.val, fits⟩] s := by
  simp [run, step, complement_add_complement, BitVec.ofInt_neg]

theorem dropEqualLeaAroundNot64 (r : Reg) (disp : Disp32) (s : State) :
    run [.lea r r disp, .complement r, .lea r r disp] s = run [.complement r] s := by
  simp [run, step, add_complement_add]

theorem fuseLeaAroundNot64 (r : Reg) (a b : Disp32) (fits : FitsDisp32 (b.val - a.val))
    (s : State) :
    run [.lea r r a, .complement r, .lea r r b] s =
      run [.complement r, .lea r r ⟨b.val - a.val, fits⟩] s := by
  simp [run, step, add_complement_add, BitVec.sub_eq_add_neg, Int.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_neg]

theorem dropSelfExchange64 (r : Reg) (s : State) :
    run [.exchange r r] s = run [] s := by
  cases s
  simp [run, step]

theorem dropDoubleExchange64 (a b : Reg) (s : State) :
    run [.exchange a b, .exchange a b] s = run [] s := by
  cases s
  simp [run, step]

theorem dropExchangeAfterCopy64 (src dst : Reg) (s : State) :
    run [.mov .w64 src dst, .exchange src dst] s = run [.mov .w64 src dst] s := by
  by_cases same : src = dst
  · subst dst
    cases s
    simp [run, step, moveValue]
  simp only [run, List.foldl_cons, List.foldl_nil, step, moveValue, write, State.mk.injEq, and_true]
  funext r
  by_cases ha : r = src <;> by_cases hb : r = dst <;> simp_all [swapRegister]

theorem fuseExchangeThenCopy64 (src dst : Reg) (s : State) :
    run [.exchange src dst, .mov .w64 src dst] s = run [.mov .w64 dst src] s := by
  by_cases same : src = dst
  · subst dst
    cases s
    simp [run, step, moveValue]
  simp only [run, List.foldl_cons, List.foldl_nil, step, moveValue, write, State.mk.injEq, and_true]
  funext r
  by_cases ha : r = src <;> by_cases hb : r = dst <;> simp_all [swapRegister]

theorem fuseExchangeConjugation64 (a b c d : Reg) (s : State) :
    run [.exchange a b, .exchange c d, .exchange a b] s =
      run [.exchange (swapRegister a b c) (swapRegister a b d)] s := by
  simp [run, step, swapRegister_conjugate]

private theorem exchangeAroundUnary (a b r : Reg) (f : BitVec 64 → BitVec 64) (s : State) :
    step (.exchange a b) (write (step (.exchange a b) s) r
      (f ((step (.exchange a b) s).gpr r))) =
      write s (swapRegister a b r) (f (s.gpr (swapRegister a b r))) := by
  simp only [step, write, State.mk.injEq, and_true]
  funext q
  have same : swapRegister a b q = r ↔ q = swapRegister a b r := by
    constructor <;> intro h <;> simpa using congrArg (swapRegister a b) h
  simp [same]

theorem fuseExchangeAroundNot64 (a b r : Reg) (s : State) :
    run [.exchange a b, .complement r, .exchange a b] s =
      run [.complement (swapRegister a b r)] s := by
  exact exchangeAroundUnary a b r (~~~ ·) s

theorem fuseExchangeAroundBswap64 (a b r : Reg) (s : State) :
    run [.exchange a b, .bswap r, .exchange a b] s =
      run [.bswap (swapRegister a b r)] s := by
  exact exchangeAroundUnary a b r reverseBytes s

private def SameExchange (a b c d : Reg) : Prop :=
  (c = a ∧ d = b) ∨ (c = b ∧ d = a)
  deriving Decidable

private theorem sameExchange_step {a b c d : Reg} (same : SameExchange a b c d) (s : State) :
    step (.exchange c d) s = step (.exchange a b) s := by
  rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · simp only [step, State.mk.injEq, and_true]
    funext r
    rw [swapRegister_comm]

inductive Rule where
  | selfMov64 | duplicateMov | overwrittenMov | copyBack64 | doubleNot64 | doubleBswap64
  | repeatedZeroExtend32 | zeroExtendAfterMove32 | swapCopies64
  | zeroLea64 | lea64 | movLea64 | notCopy64 | bswapCopy64
  | notBswap64 | bswapNot64 | notLea64 | equalLeaNot64 | leaNot64
  | emptyStackFrame64 | privateStackPushPop64
  | selfExchange64 | doubleExchange64 | copyExchange64 | exchangeCopy64 | exchangeConjugation64
  | exchangeNot64 | exchangeBswap64

def Rule.theoremName : Rule → String
  | .selfMov64 => "dropSelfMov64"
  | .duplicateMov => "dropDuplicateMov"
  | .overwrittenMov => "dropOverwrittenMov"
  | .copyBack64 => "dropCopyBack64"
  | .repeatedZeroExtend32 => "dropRepeatedZeroExtend32"
  | .zeroExtendAfterMove32 => "dropZeroExtend32AfterMove"
  | .swapCopies64 => "swapCopiesWithTemp64"
  | .doubleNot64 => "dropDoubleNot64"
  | .doubleBswap64 => "dropDoubleBswap64"
  | .zeroLea64 => "dropZeroLea64"
  | .lea64 => "fuseLea64"
  | .movLea64 => "fuseMovLea64"
  | .notCopy64 => "moveNotToDestination64"
  | .bswapCopy64 => "moveBswapToDestination64"
  | .notBswap64 => "dropNotAroundBswap64"
  | .bswapNot64 => "dropBswapAroundNot64"
  | .notLea64 => "negateLeaBetweenNot64"
  | .equalLeaNot64 => "dropEqualLeaAroundNot64"
  | .leaNot64 => "fuseLeaAroundNot64"
  | .emptyStackFrame64 => "dropEmptyStackFrame64"
  | .privateStackPushPop64 => "dropPrivateStackPushPop64"
  | .selfExchange64 => "dropSelfExchange64"
  | .doubleExchange64 => "dropDoubleExchange64"
  | .copyExchange64 => "dropExchangeAfterCopy64"
  | .exchangeCopy64 => "fuseExchangeThenCopy64"
  | .exchangeConjugation64 => "fuseExchangeConjugation64"
  | .exchangeNot64 => "fuseExchangeAroundNot64"
  | .exchangeBswap64 => "fuseExchangeAroundBswap64"

def Rule.all : List Rule :=
  [.selfMov64, .duplicateMov, .overwrittenMov, .copyBack64, .doubleNot64, .doubleBswap64,
   .repeatedZeroExtend32, .zeroExtendAfterMove32, .swapCopies64,
   .zeroLea64, .lea64, .movLea64, .notCopy64, .bswapCopy64,
   .notBswap64, .bswapNot64, .notLea64, .equalLeaNot64, .leaNot64,
   .emptyStackFrame64, .privateStackPushPop64,
   .selfExchange64, .doubleExchange64, .copyExchange64, .exchangeCopy64, .exchangeConjugation64,
   .exchangeNot64, .exchangeBswap64]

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
  | .exchange a b =>
    if same : a = b then
      some ⟨.selfExchange64, by
        subst b
        exact dropSelfExchange64 a⟩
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
      else if zeroExtend : w₁ = .w32 ∧ w₂ = .w32 ∧ src₂ = dst₁ then
        some ⟨.repeatedZeroExtend32, .first, by
          obtain ⟨rfl, rfl, rfl⟩ := zeroExtend
          subst dst₂
          exact dropRepeatedZeroExtend32 _ _⟩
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
  | .exchange a b, .exchange c d =>
    if same : SameExchange a b c d then
      some ⟨.doubleExchange64, .neither, fun s => by
        simpa only [run, List.foldl_cons, List.foldl_nil, Retain.code, sameExchange_step same]
          using dropDoubleExchange64 a b s⟩
    else none
  | .mov .w64 src dst, .exchange a b =>
    if same : SameExchange src dst a b then
      some ⟨.copyExchange64, .first, fun s => by
        simpa only [run, List.foldl_cons, List.foldl_nil, Retain.code, sameExchange_step same]
          using dropExchangeAfterCopy64 src dst s⟩
    else none
  | .exchange a b, .mov .w64 src dst =>
    if same : SameExchange src dst a b then
      some ⟨.exchangeCopy64, .replaceSecond (.mov .w64 dst src), fun s => by
        simpa only [run, List.foldl_cons, List.foldl_nil, Retain.code, sameExchange_step same]
          using fuseExchangeThenCopy64 src dst s⟩
    else none
  | _, _ => none

inductive TripleOutput where
  | replaceLast (last : Instr)
  | keepMiddle (last : Instr)
  | keepFirst (last : Instr)
  | dropLast

def TripleOutput.code (first middle : Instr) : TripleOutput → List Instr
  | .replaceLast last => [last]
  | .keepMiddle last => [middle, last]
  | .keepFirst last => [first, last]
  | .dropLast => [first, middle]

structure TripleRewrite (a b c : Instr) where
  rule : Rule
  output : TripleOutput
  sound : ∀ s, run [a, b, c] s = run (output.code a b) s

theorem TripleRewrite.fewer {a b c : Instr} (p : TripleRewrite a b c) :
    (p.output.code a b).length < [a, b, c].length := by
  cases p.output <;> simp [TripleOutput.code]

theorem TripleRewrite.inContext {a b c : Instr} (p : TripleRewrite a b c)
    (before after : List Instr) (s : State) :
    run (before ++ [a, b, c] ++ after) s = run (before ++ p.output.code a b ++ after) s := by
  simp only [run_append, p.sound]

def triple (first middle last : Instr) (allowXchg : Bool := false) :
    Option (TripleRewrite first middle last) :=
  match first, middle, last with
  | .mov .w32 src dst, .mov width midSrc midDst, .mov .w32 lastSrc lastDst =>
    if same : lastSrc = dst ∧ lastDst = dst ∧ dst ≠ midDst then
      some ⟨.zeroExtendAfterMove32, .dropLast, by
        obtain ⟨_, _, untouched⟩ := same
        subst lastSrc lastDst
        exact dropZeroExtend32AfterMove src dst width midSrc midDst untouched⟩
    else none
  | .mov .w64 a tmp, .mov .w64 b dst, .mov .w64 src out =>
    if allowXchg && ![a, b, tmp].contains .rsp then
      if same : dst = a ∧ src = tmp ∧ out = b ∧ a ≠ b ∧ a ≠ tmp ∧ b ≠ tmp then
        some ⟨.swapCopies64, .keepFirst (.exchange a b), by
          obtain ⟨_, _, _, different⟩ := same
          subst dst src out
          exact swapCopiesWithTemp64 a b tmp different⟩
      else none
    else none
  | .complement a, .mov .w64 src dst, .complement b =>
    if operands : a = src ∧ b = src ∧ src ≠ dst then
      some ⟨.notCopy64, .keepMiddle (.complement dst), by
        obtain ⟨_, _, h⟩ := operands
        subst a b
        exact moveNotToDestination64 src dst h⟩
    else none
  | .bswap a, .mov .w64 src dst, .bswap b =>
    if operands : a = src ∧ b = src ∧ src ≠ dst then
      some ⟨.bswapCopy64, .keepMiddle (.bswap dst), by
        obtain ⟨_, _, h⟩ := operands
        subst a b
        exact moveBswapToDestination64 src dst h⟩
    else none
  | .complement a, .bswap r, .complement b =>
    if same : a = r ∧ b = r then
      some ⟨.notBswap64, .replaceLast (.bswap r), by
        obtain ⟨_, _⟩ := same
        subst a b
        exact dropNotAroundBswap64 r⟩
    else none
  | .bswap a, .complement r, .bswap b =>
    if same : a = r ∧ b = r then
      some ⟨.bswapNot64, .replaceLast (.complement r), by
        obtain ⟨_, _⟩ := same
        subst a b
        exact dropBswapAroundNot64 r⟩
    else none
  | .complement a, .lea base dst disp, .complement b =>
    if same : a = base ∧ dst = base ∧ b = base then
      if fits : FitsDisp32 (-disp.val) then
        some ⟨.notLea64, .replaceLast (.lea base base ⟨-disp.val, fits⟩), by
          obtain ⟨_, _, _⟩ := same
          subst a dst b
          exact negateLeaBetweenNot64 base disp fits⟩
      else none
    else none
  | .lea base₁ dst₁ a, .complement r, .lea base₂ dst₂ b =>
    if same : base₁ = r ∧ dst₁ = r ∧ base₂ = r ∧ dst₂ = r then
      if equal : a = b then
        some ⟨.equalLeaNot64, .replaceLast (.complement r), by
          obtain ⟨_, _, _, _⟩ := same
          subst base₁ dst₁ base₂ dst₂ b
          exact dropEqualLeaAroundNot64 r a⟩
      else if fits : FitsDisp32 (b.val - a.val) then
        some ⟨.leaNot64, .keepMiddle (.lea r r ⟨b.val - a.val, fits⟩), by
          obtain ⟨_, _, _, _⟩ := same
          subst base₁ dst₁ base₂ dst₂
          exact fuseLeaAroundNot64 r a b fits⟩
      else none
    else none
  | .exchange a b, .exchange c d, .exchange e f =>
    if same : SameExchange a b e f then
      some ⟨.exchangeConjugation64, .replaceLast (.exchange (swapRegister a b c) (swapRegister a b d)),
        fun s => by
          simpa only [run, List.foldl_cons, List.foldl_nil, TripleOutput.code, sameExchange_step same]
            using fuseExchangeConjugation64 a b c d s⟩
    else none
  | .exchange a b, .complement r, .exchange c d =>
    if same : SameExchange a b c d then
      some ⟨.exchangeNot64, .replaceLast (.complement (swapRegister a b r)), fun s => by
        simpa only [run, List.foldl_cons, List.foldl_nil, TripleOutput.code, sameExchange_step same]
          using fuseExchangeAroundNot64 a b r s⟩
    else none
  | .exchange a b, .bswap r, .exchange c d =>
    if same : SameExchange a b c d then
      some ⟨.exchangeBswap64, .replaceLast (.bswap (swapRegister a b r)), fun s => by
        simpa only [run, List.foldl_cons, List.foldl_nil, TripleOutput.code, sameExchange_step same]
          using fuseExchangeAroundBswap64 a b r s⟩
    else none
  | _, _, _ => none

end AsmrOpt
