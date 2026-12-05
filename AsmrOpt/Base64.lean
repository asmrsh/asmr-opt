import AsmrOpt.Source

namespace AsmrOpt.Base64

private def prefixOnes (mask : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => mask % 2 + prefixOnes (mask / 2) n

private def mask : Nat := 0x3f3f3f3f3f3f3f3f

private def scalarLane (x : BitVec 64) (i : Fin 8) : BitVec 8 :=
  let word := reverseBytes x
  let shift := 58 - i.val * 6
  if i.val = 0 then (word >>> shift).setWidth 8
  else if i.val < 6 then ((word >>> shift) &&& 63).setWidth 8
  else (((word.setWidth 32) >>> shift) &&& 63).setWidth 8

/-- Follow a byte lane through the final BSWAP and the PDEP bit routing. -/
private def depositedLane (x : BitVec 64) (i : Fin 8) : BitVec 8 :=
  let source := reverseBytes x >>> (16 : Nat)
  let bit (j : Nat) :=
    let position := (7 - i.val) * 8 + j
    ((mask >>> position) % 2 == 1) && source.getLsbD (prefixOnes mask position)
  BitVec.ofBoolListLE [bit 0, bit 1, bit 2, bit 3, bit 4, bit 5, bit 6, bit 7]

private theorem eachLane {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> subst i <;> assumption

private theorem deposit_matches (x : BitVec 64) (i : Fin 8) :
    depositedLane x i = scalarLane x i := by
  apply eachLane (P := fun i => depositedLane x i = scalarLane x i)
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro bit bound
    refine eachLane (P := fun b =>
      (depositedLane x _).getLsbD b.val = (scalarLane x _).getLsbD b.val)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨bit, bound⟩
    all_goals
      simp only [depositedLane, scalarLane]
      generalize reverseBytes x = word
      rw [BitVec.getLsbD_ofBoolListLE]
      simp (config := { failIfUnchanged := false }) only
        [show (2 : Fin 8).val = 2 by rfl, show (3 : Fin 8).val = 3 by rfl,
        show (4 : Fin 8).val = 4 by rfl, show (5 : Fin 8).val = 5 by rfl,
        show (6 : Fin 8).val = 6 by rfl, show (7 : Fin 8).val = 7 by rfl]
      simp [mask, prefixOnes] <;>
        (symm; apply BitVec.getLsbD_of_ge; decide)

private def offsets : List Int := [65, 71, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -19, -16, 0, 0]

private def rfc4648 (digit : BitVec 8) : BitVec 8 :=
  if digit < 26 then digit + 65
  else if digit < 52 then digit + 71
  else if digit < 62 then digit - 4
  else if digit = 62 then 43 else 47

/-- Lane semantics for PSUBUSB, PCMPGTB, PSUBB, PSHUFB and PADDB. -/
private def translate (digit : BitVec 8) : BitVec 8 :=
  let saturated := if digit < 51 then 0 else digit - 51
  let greater := if BitVec.slt 25 digit then 255 else 0
  let index := saturated - greater
  let offset := if index.getLsbD 7 then 0
    else BitVec.ofInt 8 (offsets[(index &&& 15).toNat]?.getD 0)
  digit + offset

private theorem translate_matches :
    ∀ index : Fin 64, translate (BitVec.ofNat 8 index.val) = rfc4648 (BitVec.ofNat 8 index.val) := by
  decide

private theorem scalarLane_lt (x : BitVec 64) (i : Fin 8) : (scalarLane x i).toNat < 64 := by
  unfold scalarLane
  split
  · rename_i first
    simp only [first, Nat.zero_mul, Nat.sub_zero, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    have bound := (reverseBytes x).isLt
    rw [Nat.shiftRight_eq_div_pow]
    omega
  · split
    all_goals
      simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.and_lt_two_pow _ (by decide : 63 < 2 ^ 6))

private def pack (lane : Fin 8 → BitVec 8) : BitVec 64 :=
  lane 7 ++ lane 6 ++ lane 5 ++ lane 4 ++ lane 3 ++ lane 2 ++ lane 1 ++ lane 0

private theorem pack_extract (lane : Fin 8 → BitVec 8) (i : Fin 8) :
    (pack lane).extractLsb' (i.val * 8) 8 = lane i := by
  apply eachLane (P := fun i => (pack lane).extractLsb' (i.val * 8) 8 = lane i)
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro bit bound
    simp only [pack, BitVec.getLsbD_extractLsb', bound, decide_true, Bool.true_and]
    repeat first
      | rw [BitVec.getLsbD_append]
      | rw [ite_eq_left (by omega)]
      | rw [ite_eq_right (by omega)]
    congr 1 <;> omega

private abbrev Memory := BitVec 64 → BitVec 8

private def scalarEncode6 (mem : Memory) (src dst : BitVec 64) (alphabet : BitVec 8 → BitVec 8) :
    Memory :=
  let word := load64 mem src
  fun address =>
    let index := (address - dst).toNat
    if inside : index < 8 then alphabet (scalarLane word ⟨index, inside⟩) else mem address

private def vectorEncode6 (mem : Memory) (src dst : BitVec 64) : Memory :=
  store64 mem dst (pack fun i => translate (depositedLane (load64 mem src) i))

/-- For the immutable standard alphabet, the eight byte stores equal one packed store. -/
theorem scalarToVectorEncode6 (mem : Memory) (src dst : BitVec 64)
    (alphabet : BitVec 8 → BitVec 8) (standard : ∀ digit, digit.toNat < 64 → alphabet digit = rfc4648 digit) :
    scalarEncode6 mem src dst alphabet = vectorEncode6 mem src dst := by
  funext address
  simp only [scalarEncode6, vectorEncode6, store64]
  by_cases inside : (address - dst).toNat < 8
  · let index : Fin 8 := ⟨_, inside⟩
    let digit := scalarLane (load64 mem src) index
    have valid : digit.toNat < 64 := scalarLane_lt _ index
    rw [dite_eq_left inside, ite_eq_left inside, pack_extract _ index, deposit_matches, standard digit valid]
    exact (by simpa using (translate_matches ⟨digit.toNat, valid⟩).symm)
  · rw [dite_eq_right inside, ite_eq_right inside]

theorem vectorToScalarEncode6 (mem : Memory) (src dst : BitVec 64)
    (alphabet : BitVec 8 → BitVec 8) (standard : ∀ digit, digit.toNat < 64 → alphabet digit = rfc4648 digit) :
    vectorEncode6 mem src dst = scalarEncode6 mem src dst alphabet :=
  (scalarToVectorEncode6 mem src dst alphabet standard).symm

def marker : String := "# asmr-opt: base64-rfc4648-bmi2-ssse3"

private def header : String := ".macro b64_encode6 input,out"

private def scalarBody : List String :=
  ["movq \\input,%r14", "bswapq %r14"] ++
    (List.range 8).flatMap fun i =>
      let shift := 58 - 6 * i
      let extract :=
        if i == 7 then ["shrl $16,%r14d", "andl $63,%r14d"]
        else
          (if i == 6 then ["movl %r14d,%r15d", "shrl $22,%r15d"]
            else ["movq %r14,%r15", s!"shrq ${shift},%r15"]) ++
          (if i == 0 then [] else ["andl $63,%r15d"])
      let index := if i == 7 then "%r14" else "%r15"
      extract ++ [s!"movzbl 3({index},%r10),%ebp", s!"movb %bpl,(\\out+{i})(%r11,%r9)"]

private def vectorBody : List String :=
  ["movq \\input, %r14", "bswapq %r14", "shrq $16, %r14",
   s!"movabsq ${mask}, %r15", "pdepq %r15, %r14, %r14", "bswapq %r14",
   "movq %r14, %xmm0", "movdqa %xmm0, %xmm1", "movdqa %xmm0, %xmm2",
   "psubusb .Lasmr_opt_b64_51(%rip), %xmm1", "pcmpgtb .Lasmr_opt_b64_25(%rip), %xmm2",
   "psubb %xmm2, %xmm1", "movdqa .Lasmr_opt_b64_offsets(%rip), %xmm2",
   "pshufb %xmm1, %xmm2", "paddb %xmm2, %xmm0", "movq %xmm0, (\\out)(%r11,%r9)"]

private def constants : List String :=
  [".pushsection .rodata", ".p2align 4", ".Lasmr_opt_b64_51:", "    .fill 16, 1, 51",
   ".Lasmr_opt_b64_25:", "    .fill 16, 1, 25", ".Lasmr_opt_b64_offsets:",
   "    .byte " ++ String.intercalate ", " (offsets.map toString), ".popsection"]

structure Finding where
  first : Nat
  last : Nat
  declared : Bool
  output : String
  sound : ∀ mem src dst alphabet,
    (∀ digit, digit.toNat < 64 → alphabet digit = rfc4648 digit) →
    scalarEncode6 mem src dst alphabet = vectorEncode6 mem src dst

def cost : String := s!"{scalarBody.length} → {vectorBody.length} per macro expansion"

private def normalize (line : String) : String :=
  let code := (line.takeWhile (· != '#')).toString
  String.intercalate "," ((code.splitOn ",").map fun part =>
    String.intercalate " " ((part.splitToList Char.isWhitespace).filter (!·.isEmpty)))

/-- Only the full scalar macro body is eligible. Every expansion needs the declared contract. -/
def find (source : String) : Option Finding := do
  let lines := (source.splitOn "\n").toArray
  let expected := [header] ++ scalarBody ++ [".endm"]
  let starts := (lines.toList.zipIdx.filter fun (line, _) =>
    (trim line).startsWith ".macro" && normalize line == header).map Prod.snd
  let [start] := starts | none
  let stop := start + expected.length
  unless (lines.extract start stop).toList.map normalize == expected do none
  let declared := start > 0 && (lines[start - 1]?).any (fun line => trim line == marker)
  let comments := (lines.extract (start + 1) (stop - 1)).toList.filterMap fun line =>
    let comment := (line.dropWhile (· != '#')).toString
    if comment.isEmpty then none else some ("    " ++ comment)
  let result := (lines.extract 0 (start + 1)).toList ++ comments ++ vectorBody.map ("    " ++ ·) ++
    [lines[stop - 1]!] ++ constants ++ (lines.extract stop lines.size).toList
  return ⟨start + 1, stop, declared, String.intercalate "\n" result, scalarToVectorEncode6⟩

end AsmrOpt.Base64
