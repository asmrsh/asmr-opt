import AsmrOpt.Rules

namespace AsmrOpt

def Instr.stackIndependent : Instr → Prop
  | .mov _ src dst | .lea src dst _ | .exchange src dst => src ≠ .rsp ∧ dst ≠ .rsp
  | .complement dst | .bswap dst => dst ≠ .rsp
  | _ => False

instance (i : Instr) : Decidable i.stackIndependent := by
  cases i <;> unfold Instr.stackIndependent <;> infer_instance

private theorem step_write_rsp (i : Instr) (s : State) (sp : BitVec 64)
    (independent : i.stackIndependent) :
    step i (write s .rsp sp) = write (step i s) .rsp sp := by
  cases i with
  | mov width src dst =>
    obtain ⟨srcSafe, dstSafe⟩ := independent
    simp only [step, read_write_other _ _ _ _ srcSafe]
    exact write_commute _ _ _ _ _ (Ne.symm dstSafe)
  | lea src dst disp =>
    obtain ⟨srcSafe, dstSafe⟩ := independent
    simp only [step, read_write_other _ _ _ _ srcSafe]
    exact write_commute _ _ _ _ _ (Ne.symm dstSafe)
  | complement dst =>
    simp only [step, read_write_other _ _ _ _ independent]
    exact write_commute _ _ _ _ _ (Ne.symm independent)
  | bswap dst =>
    simp only [step, read_write_other _ _ _ _ independent]
    exact write_commute _ _ _ _ _ (Ne.symm independent)
  | exchange a b =>
    obtain ⟨ha, hb⟩ := independent
    by_cases hab : a = b
    · subst b
      simp [step]
    simp only [step, write, State.mk.injEq, and_true]
    funext r
    by_cases hr : r = .rsp
    · subst r
      simp [swapRegister, Ne.symm ha, Ne.symm hb]
    · by_cases ra : r = a <;> by_cases rb : r = b <;>
        simp [swapRegister, hr, ra, rb, ha, hb, Ne.symm hab]
  | stackAdjust _ | push _ | pop _ => contradiction

private theorem run_write_rsp (body : List Instr) (s : State) (sp : BitVec 64)
    (independent : ∀ i ∈ body, i.stackIndependent) :
    run body (write s .rsp sp) = write (run body s) .rsp sp := by
  induction body generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change run tail (step i (write s .rsp sp)) = write (run tail (step i s)) .rsp sp
    rw [step_write_rsp i s sp (independent i (by simp))]
    exact ih _ (fun j h => independent j (List.mem_cons_of_mem _ h))

theorem dropEmptyStackFrame64 (enter leave : Disp32) (body : List Instr)
    (balanced : enter.val + leave.val = 0)
    (independent : ∀ i ∈ body, i.stackIndependent) (s : State) :
    run ([.stackAdjust enter] ++ body ++ [.stackAdjust leave]) s = run body s := by
  have rspUnchanged : (run body s).gpr .rsp = s.gpr .rsp := by
    have same := run_write_rsp body s (s.gpr .rsp) independent
    simpa using congrArg (fun t : State => t.gpr .rsp) same
  rw [run_append, run_append]
  change step (.stackAdjust leave) (run body (write s .rsp (s.gpr .rsp + BitVec.ofInt 64 enter.val))) =
    run body s
  rw [run_write_rsp _ _ _ independent]
  simp [step, BitVec.add_assoc, ← BitVec.ofInt_add, balanced, ← rspUnchanged]

structure FrameRewrite (enter : Disp32) (body : List Instr) (leave : Disp32) : Type where
  sound : ∀ s, run ([.stackAdjust enter] ++ body ++ [.stackAdjust leave]) s = run body s

def stackFrame (enter leave : Disp32) (body : List Instr) : Option (FrameRewrite enter body leave) :=
  if balanced : enter.val + leave.val = 0 then
    if enter.val < 0 then
      if safe : (body.all fun i => decide i.stackIndependent) = true then
        some ⟨dropEmptyStackFrame64 enter leave body balanced
          (fun i h => of_decide_eq_true ((List.all_eq_true.mp safe) i h))⟩
      else none
    else none
  else none

/-- The eight bytes below the incoming stack pointer are the only unobserved bytes. -/
def SameOutsideScratch (base : BitVec 64) (a b : State) : Prop :=
  a.gpr = b.gpr ∧ a.rflags = b.rflags ∧
    ∀ address, 8 ≤ (address - base).toNat → a.memory address = b.memory address

theorem dropPrivateStackPushPop64 (src dst : Reg) (s : State) :
    SameOutsideScratch (s.gpr .rsp - 8) (run [.push src, .pop dst] s) (run [.mov .w64 src dst] s) := by
  let base := s.gpr .rsp - 8
  let stored := { s with memory := store64 s.memory base (s.gpr src) }
  let pushed := write stored .rsp base
  change SameOutsideScratch base (step (.pop dst) pushed) (write s dst (s.gpr src))
  have rsp : pushed.gpr .rsp = base := by simp [pushed]
  have loaded : load64 pushed.memory base = s.gpr src := load64_store64 _ _ _
  have popped : step (.pop dst) pushed = write stored dst (s.gpr src) := by
    simp only [step, rsp, loaded, pushed, write_overwrite, base, BitVec.sub_add_cancel]
    exact congrArg (fun t => write t dst (s.gpr src)) (write_self stored .rsp)
  rw [popped]
  refine ⟨rfl, rfl, ?_⟩
  intro address outside
  exact ite_eq_right (Nat.not_lt.mpr outside)

structure ScratchRewrite (first last : Instr) where
  replacement : Instr
  sound : ∀ s, SameOutsideScratch (s.gpr .rsp - 8) (run [first, last] s) (run [replacement] s)

def privatePushPop (first last : Instr) : Option (ScratchRewrite first last) :=
  match first, last with
  | .push src, .pop dst =>
    some ⟨.mov .w64 src dst, dropPrivateStackPushPop64 src dst⟩
  | _, _ => none

end AsmrOpt
