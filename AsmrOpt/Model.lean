import Std.Tactic.BVDecide

namespace AsmrOpt

inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

inductive Width where
  | w32 | w64
  deriving DecidableEq, Repr

def FitsDisp32 (n : Int) : Prop := -2147483648 ≤ n ∧ n ≤ 2147483647
  deriving Decidable

abbrev Disp32 := { n : Int // FitsDisp32 n }

inductive Instr where
  | mov (width : Width) (src dst : Reg)
  | complement (dst : Reg)
  | bswap (dst : Reg)
  | exchange (a b : Reg)
  | lea (base dst : Reg) (disp : Disp32)
  | stackAdjust (disp : Disp32)
  | push (src : Reg)
  | pop (dst : Reg)
  deriving DecidableEq, Repr

structure State where
  gpr : Reg → BitVec 64
  rflags : BitVec 64
  memory : BitVec 64 → BitVec 8

def write (s : State) (dst : Reg) (value : BitVec 64) : State :=
  { s with gpr := fun r => if r = dst then value else s.gpr r }

@[simp] theorem read_write_same (s : State) (r : Reg) (v : BitVec 64) :
    (write s r v).gpr r = v := by simp [write]

@[simp] theorem read_write_other (s : State) (a b : Reg) (v : BitVec 64) (h : a ≠ b) :
    (write s b v).gpr a = s.gpr a := by simp [write, h]

@[simp] theorem write_self (s : State) (r : Reg) :
    write s r (s.gpr r) = s := by
  cases s
  simp only [write, State.mk.injEq, and_true]
  funext q
  split
  · rename_i h
    rw [h]
  · rfl

@[simp] theorem write_overwrite (s : State) (r : Reg) (a b : BitVec 64) :
    write (write s r a) r b = write s r b := by
  simp only [write, State.mk.injEq, and_true]
  funext q
  split <;> simp_all

theorem write_commute (s : State) (a b : Reg) (x y : BitVec 64) (h : a ≠ b) :
    write (write s a x) b y = write (write s b y) a x := by
  simp only [write, State.mk.injEq, and_true]
  funext q
  by_cases ha : q = a
  · subst q
    simp [h]
  · simp [ha]

def moveValue (width : Width) (x : BitVec 64) : BitVec 64 :=
  match width with
  | .w32 => x &&& 0xffffffff
  | .w64 => x

theorem moveValue_idempotent (width : Width) (x : BitVec 64) :
    moveValue width (moveValue width x) = moveValue width x := by
  cases width <;> simp [moveValue, BitVec.and_assoc]

def reverseBytes (x : BitVec 64) : BitVec 64 :=
  x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 ++
    x.extractLsb' 32 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 48 8 ++ x.extractLsb' 56 8

theorem reverseBytes_involutive (x : BitVec 64) : reverseBytes (reverseBytes x) = x := by
  unfold reverseBytes
  bv_decide

private theorem extractNot {x : BitVec 64} {start length : Nat}
    (fits : start + length ≤ 64) :
    (~~~x).extractLsb' start length = ~~~(x.extractLsb' start length) := by
  ext i bound
  simp
  omega

theorem reverseBytes_not (x : BitVec 64) : reverseBytes (~~~x) = ~~~(reverseBytes x) := by
  unfold reverseBytes
  simp (disch := decide) only [extractNot]
  repeat rw [BitVec.not_append]

private theorem complement_add (x offset : BitVec 64) :
    ~~~(x + offset) = (~~~x) - offset := by
  rw [BitVec.not_eq_neg_add (x + offset), BitVec.not_eq_neg_add x, BitVec.neg_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [BitVec.add_comm (-offset) (-(1#64))]

theorem complement_add_complement (x offset : BitVec 64) :
    ~~~((~~~x) + offset) = x + -offset := by
  rw [complement_add, BitVec.not_not, BitVec.sub_eq_add_neg]

theorem add_complement_add (x a b : BitVec 64) :
    (~~~(x + a)) + b = (~~~x) + (b - a) := by
  rw [complement_add, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-a) b,
    ← BitVec.sub_eq_add_neg]

def store64 (memory : BitVec 64 → BitVec 8) (base value : BitVec 64) : BitVec 64 → BitVec 8 :=
  fun address =>
    let index := (address - base).toNat
    if index < 8 then value.extractLsb' (index * 8) 8 else memory address

def load64 (memory : BitVec 64 → BitVec 8) (base : BitVec 64) : BitVec 64 :=
  memory (base + 7) ++ memory (base + 6) ++ memory (base + 5) ++ memory (base + 4) ++
    memory (base + 3) ++ memory (base + 2) ++ memory (base + 1) ++ memory base

theorem load64_store64 (memory : BitVec 64 → BitVec 8) (base value : BitVec 64) :
    load64 (store64 memory base value) base = value := by
  unfold load64 store64
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.sub_self]
  bv_decide

def swapRegister (a b r : Reg) : Reg :=
  if r = a then b else if r = b then a else r

@[simp] theorem swapRegister_self (a r : Reg) : swapRegister a a r = r := by
  by_cases h : r = a <;> simp [swapRegister, h]

theorem swapRegister_comm (a b r : Reg) : swapRegister a b r = swapRegister b a r := by
  by_cases ha : r = a <;> by_cases hb : r = b <;> simp_all [swapRegister]

@[simp] theorem swapRegister_twice (a b r : Reg) :
    swapRegister a b (swapRegister a b r) = r := by
  by_cases equal : a = b
  · subst b
    simp
  by_cases ha : r = a
  · subst r
    simp [swapRegister, Ne.symm equal]
  by_cases hb : r = b
  · subst r
    simp [swapRegister, Ne.symm equal]
  · simp [swapRegister, ha, hb]

theorem swapRegister_conjugate (a b c d r : Reg) :
    swapRegister a b (swapRegister c d (swapRegister a b r)) =
      swapRegister (swapRegister a b c) (swapRegister a b d) r := by
  have equivalent (s : Reg) : swapRegister a b r = s ↔ r = swapRegister a b s := by
    constructor
    · intro h
      simpa using congrArg (swapRegister a b) h
    · intro h
      simpa using congrArg (swapRegister a b) h
  change swapRegister a b (if swapRegister a b r = c then d
    else if swapRegister a b r = d then c else swapRegister a b r) =
    (if r = swapRegister a b c then swapRegister a b d
     else if r = swapRegister a b d then swapRegister a b c else r)
  simp only [equivalent c, equivalent d]
  split
  · rfl
  · split
    · rfl
    · exact swapRegister_twice a b r

def step (i : Instr) (s : State) : State :=
  match i with
  | .mov width src dst => write s dst (moveValue width (s.gpr src))
  | .complement dst => write s dst (~~~s.gpr dst)
  | .bswap dst => write s dst (reverseBytes (s.gpr dst))
  | .exchange a b => { s with gpr := fun r => s.gpr (swapRegister a b r) }
  | .lea base dst disp => write s dst (s.gpr base + BitVec.ofInt 64 disp.val)
  | .stackAdjust disp => write s .rsp (s.gpr .rsp + BitVec.ofInt 64 disp.val)
  | .push src =>
    let base := s.gpr .rsp - 8
    { write s .rsp base with memory := store64 s.memory base (s.gpr src) }
  | .pop dst =>
    let base := s.gpr .rsp
    write (write s .rsp (base + 8)) dst (load64 s.memory base)

def run (code : List Instr) (s : State) : State :=
  code.foldl (fun current i => step i current) s

theorem run_append (a b : List Instr) (s : State) :
    run (a ++ b) s = run b (run a s) := List.foldl_append

end AsmrOpt
