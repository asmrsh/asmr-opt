import AsmrOpt.Model

namespace AsmrOpt

namespace Symbolic

inductive Expr where
  | input (reg : Reg)
  | low32 (value : Expr)
  | complement (value : Expr)
  | reverse (value : Expr)
  | offset (value : Expr) (delta : BitVec 64)
  deriving DecidableEq

def Expr.eval (s : State) : Expr → BitVec 64
  | .input reg => s.gpr reg
  | .low32 x => moveValue .w32 (x.eval s)
  | .complement x => ~~~(x.eval s)
  | .reverse x => reverseBytes (x.eval s)
  | .offset x delta => x.eval s + delta

private def low32 : Expr → Expr
  | .low32 x => .low32 x
  | x => .low32 x

private def offset (delta : BitVec 64) (x : Expr) : Expr :=
  match x with
  | .offset base old =>
    let sum := old + delta
    if sum = 0 then base else .offset base sum
  | x => if delta = 0 then x else .offset x delta

private def complement : Expr → Expr
  | .complement x => x
  | .offset x delta => offset (-delta) (complement x)
  | x => .complement x

private def reverse : Expr → Expr
  | .reverse x => x
  | .complement x => complement (reverse x)
  | x => .reverse x

@[simp] private theorem eval_low32 (s : State) (x : Expr) :
    (low32 x).eval s = moveValue .w32 (x.eval s) := by
  cases x <;> simp [low32, Expr.eval, moveValue_idempotent]

@[simp] private theorem eval_offset (s : State) (delta : BitVec 64) (x : Expr) :
    (offset delta x).eval s = x.eval s + delta := by
  cases x <;> simp [offset, Expr.eval, BitVec.add_assoc] <;> (split <;> simp_all [Expr.eval])

@[simp] private theorem eval_complement (s : State) (x : Expr) :
    (complement x).eval s = ~~~(x.eval s) := by
  induction x with
  | offset base delta ih =>
    simp only [complement, eval_offset, ih, Expr.eval]
    simpa using (complement_add_complement (~~~(base.eval s)) delta).symm
  | _ => simp [complement, Expr.eval]

@[simp] private theorem eval_reverse (s : State) (x : Expr) :
    (reverse x).eval s = reverseBytes (x.eval s) := by
  induction x <;> simp_all [reverse, Expr.eval, reverseBytes_involutive, reverseBytes_not]

private abbrev Registers := Reg → Expr

private def setReg (regs : Registers) (dst : Reg) (x : Expr) : Registers :=
  fun r => if r = dst then x else regs r

private def denotation (s : State) (regs : Registers) : State :=
  { s with gpr := fun r => (regs r).eval s }

@[simp] private theorem denote_set (s : State) (regs : Registers) (dst : Reg) (x : Expr) :
    denotation s (setReg regs dst x) = write (denotation s regs) dst (x.eval s) := by
  simp only [denotation, setReg, write, State.mk.injEq, and_true]
  funext r
  split <;> simp_all

private def execInstr (regs : Registers) : Instr → Option Registers
  | .mov .w32 src dst => some (setReg regs dst (low32 (regs src)))
  | .mov .w64 src dst => some (setReg regs dst (regs src))
  | .complement dst => some (setReg regs dst (complement (regs dst)))
  | .bswap dst => some (setReg regs dst (reverse (regs dst)))
  | .exchange a b => some (fun r => regs (swapRegister a b r))
  | .lea base dst disp => some (setReg regs dst (offset (BitVec.ofInt 64 disp.val) (regs base)))
  | .stackAdjust _ | .push _ | .pop _ => none

private theorem execInstr_sound (s : State) (regs out : Registers) (i : Instr)
    (h : execInstr regs i = some out) :
    step i (denotation s regs) = denotation s out := by
  cases i with
  | mov width src dst =>
    cases width <;>
      simp only [execInstr, Option.some.injEq] at h <;>
      subst out <;> simp [step, moveValue] <;> rfl
  | complement dst | bswap dst | exchange _ _ | lea _ _ _ =>
    simp only [execInstr, Option.some.injEq] at h
    subst out
    simp [step] <;> rfl
  | stackAdjust _ | push _ | pop _ => simp [execInstr] at h

private def exec (code : List Instr) (regs : Registers) : Option Registers :=
  match code with
  | [] => some regs
  | i :: tail => do exec tail (← execInstr regs i)

private theorem exec_sound (code : List Instr) (s : State) (regs out : Registers)
    (h : exec code regs = some out) :
    run code (denotation s regs) = denotation s out := by
  induction code generalizing regs with
  | nil =>
    simp [exec] at h
    subst out
    rfl
  | cons i tail ih =>
    cases next : execInstr regs i with
    | none => simp [exec, next] at h
    | some r =>
      change run tail (step i (denotation s regs)) = denotation s out
      rw [execInstr_sound s regs r i next]
      apply ih
      simpa [exec, next] using h

private def registers : List Reg :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

private theorem mem_registers (reg : Reg) : reg ∈ registers := by
  cases reg <;> decide

def signature (code : List Instr) : Option (List Expr) :=
  (exec code Expr.input).map (fun regs => registers.map regs)

private theorem denotation_eq (s : State) (a b : Registers)
    (equal : registers.map a = registers.map b) :
    denotation s a = denotation s b := by
  have each := List.map_inj_left.mp equal
  have eqRegs : a = b := funext (fun r => each r (mem_registers r))
  rw [eqRegs]

/-- Equality of successful symbolic executions establishes equality of the full machine state. -/
theorem equivalent_of_signature (before after : List Instr)
    (supported : (signature before).isSome = true) (equal : signature before = signature after)
    (s : State) : run before s = run after s := by
  unfold signature at supported equal
  cases lhs : exec before Expr.input with
  | none => simp [lhs] at supported
  | some left =>
    cases rhs : exec after Expr.input with
    | none => simp [lhs, rhs] at equal
    | some right =>
      have initials : denotation s Expr.input = s := by cases s; rfl
      have same := denotation_eq s left right (by simpa [lhs, rhs] using equal)
      simpa only [initials] using
        calc
          run before (denotation s Expr.input) = denotation s left :=
            exec_sound before s Expr.input left lhs
          _ = denotation s right := same
          _ = run after (denotation s Expr.input) :=
            (exec_sound after s Expr.input right rhs).symm

end Symbolic
end AsmrOpt
