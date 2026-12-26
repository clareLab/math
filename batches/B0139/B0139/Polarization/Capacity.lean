module

public import B0139.Polarization.Outputs

@[expose] public section

namespace B0139

open Finset Real

section Capacity

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]

noncomputable def outputLaw (C : Statements.BinaryInputSymmetricChannel 𝒴) (ν : ZMod 2 → ℝ)
    (y : 𝒴) : ℝ :=
  ∑ x, ν x * C.W x y

noncomputable def rowEntropy (C : Statements.BinaryInputSymmetricChannel 𝒴) (x : ZMod 2) : ℝ :=
  ∑ y, negMulLog (C.W x y)

theorem univ_zmod_two : (univ : Finset (ZMod 2)) = {0, 1} := by decide

theorem sum_zmod_two (f : ZMod 2 → ℝ) : ∑ x, f x = f 0 + f 1 := by
  rw [univ_zmod_two, sum_pair (by decide)]

theorem add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by
  rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]

omit [DecidableEq 𝒴] in
theorem law_fst_channel (C : Statements.BinaryInputSymmetricChannel 𝒴) (ν : ZMod 2 → ℝ)
    (a : ZMod 2) : law (fun ω : ZMod 2 × 𝒴 => ν ω.1 * C.W ω.1 ω.2) Prod.fst a = ν a := by
  unfold law
  rw [sum_filter, Fintype.sum_prod_type]
  have h : ∀ x, ∑ y, (if x = a then ν x * C.W x y else 0) = if x = a then ν x else 0 :=
    fun x => by split_ifs <;> simp [← mul_sum, C.sum_eq_one]
  simp only [h]
  simp

theorem law_snd_channel (C : Statements.BinaryInputSymmetricChannel 𝒴) (ν : ZMod 2 → ℝ)
    (y : 𝒴) :
    law (fun ω : ZMod 2 × 𝒴 => ν ω.1 * C.W ω.1 ω.2) Prod.snd y = outputLaw C ν y := by
  unfold law outputLaw
  rw [sum_filter, Fintype.sum_prod_type]
  simp

theorem law_id_channel (C : Statements.BinaryInputSymmetricChannel 𝒴) (ν : ZMod 2 → ℝ)
    (ω : ZMod 2 × 𝒴) :
    law (fun ω : ZMod 2 × 𝒴 => ν ω.1 * C.W ω.1 ω.2) id ω = ν ω.1 * C.W ω.1 ω.2 := by
  unfold law
  rw [sum_filter]
  simp

theorem mutualInformation_eq (C : Statements.BinaryInputSymmetricChannel 𝒴) (ν : ZMod 2 → ℝ) :
    Statements.mutualInformation C ν =
      (∑ y, negMulLog (outputLaw C ν y) - ∑ x, ν x * rowEntropy C x) / Real.log 2 := by
  unfold Statements.mutualInformation
  rw [entropy_eq_entropyNats, entropy_eq_entropyNats, entropy_eq_entropyNats]
  unfold entropyNats
  simp only [law_fst_channel, law_snd_channel, law_id_channel]
  rw [Fintype.sum_prod_type]
  have h : ∀ x, ∑ y, negMulLog (ν x * C.W x y) = negMulLog (ν x) + ν x * rowEntropy C x := by
    intro x
    unfold rowEntropy
    simp only [negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, C.sum_eq_one, one_mul]
  simp only [h, sum_add_distrib]
  ring

omit [DecidableEq 𝒴] in
theorem rowEntropy_add_one (C : Statements.BinaryInputSymmetricChannel 𝒴) (x : ZMod 2) :
    rowEntropy C (x + 1) = rowEntropy C x := by
  unfold rowEntropy
  rw [← Equiv.sum_comp C.ι (fun y => negMulLog (C.W (x + 1) y))]
  simp only [C.symm]

omit [DecidableEq 𝒴] in
theorem outputLaw_flip (C : Statements.BinaryInputSymmetricChannel 𝒴) (ν : ZMod 2 → ℝ) (y : 𝒴) :
    outputLaw C (fun x => ν (x + 1)) (C.ι y) = outputLaw C ν y := by
  unfold outputLaw
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod 2)) (fun x => ν (x + 1) * C.W x (C.ι y))]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, add_one_add_one, C.symm]

theorem mutualInformation_le_uniform (C : Statements.BinaryInputSymmetricChannel 𝒴)
    {ν : ZMod 2 → ℝ} (hν : Statements.IsProbability ν) :
    Statements.mutualInformation C ν ≤ Statements.mutualInformation C (fun _ => 1 / 2) := by
  rw [mutualInformation_eq, mutualInformation_eq]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  have h1 : ν 0 + ν 1 = 1 := by rw [← sum_zmod_two]; exact hν.2
  have hrow : rowEntropy C 1 = rowEntropy C 0 := by
    have := rowEntropy_add_one C 0
    rwa [zero_add] at this
  have hlin : ν 0 * rowEntropy C 0 + ν 1 * rowEntropy C 0 = rowEntropy C 0 := by
    rw [← add_mul, h1, one_mul]
  have hflip : ∑ y, negMulLog (outputLaw C (fun x => ν (x + 1)) y) =
      ∑ y, negMulLog (outputLaw C ν y) := by
    rw [← Equiv.sum_comp C.ι (fun y => negMulLog (outputLaw C (fun x => ν (x + 1)) y))]
    simp only [outputLaw_flip]
  have hmid : ∀ y, outputLaw C (fun _ => 1 / 2) y =
      (1 / 2 : ℝ) * outputLaw C ν y + (1 / 2 : ℝ) * outputLaw C (fun x => ν (x + 1)) y := by
    intro y
    have e1 : outputLaw C (fun _ => 1 / 2) y = 1 / 2 * C.W 0 y + 1 / 2 * C.W 1 y :=
      sum_zmod_two _
    have e2 : outputLaw C ν y = ν 0 * C.W 0 y + ν 1 * C.W 1 y := sum_zmod_two _
    have e3 : outputLaw C (fun x => ν (x + 1)) y = ν 1 * C.W 0 y + ν 0 * C.W 1 y := by
      rw [outputLaw, sum_zmod_two, zero_add, show (1 : ZMod 2) + 1 = 0 by decide]
    rw [e1, e2, e3]
    linear_combination (-(1 / 2) * C.W 0 y - (1 / 2) * C.W 1 y) * h1
  have hq0 : ∀ (ρ : ZMod 2 → ℝ), (∀ x, 0 ≤ ρ x) → ∀ y, 0 ≤ outputLaw C ρ y :=
    fun ρ hρ y => sum_nonneg fun x _ => mul_nonneg (hρ x) (C.nonneg x y)
  have hconc : ∀ y, (1 / 2 : ℝ) * negMulLog (outputLaw C ν y) +
      (1 / 2 : ℝ) * negMulLog (outputLaw C (fun x => ν (x + 1)) y) ≤
      negMulLog (outputLaw C (fun _ => 1 / 2) y) := by
    intro y
    have := concaveOn_negMulLog.2 (Set.mem_Ici.2 (hq0 ν hν.1 y))
      (Set.mem_Ici.2 (hq0 _ (fun x => hν.1 (x + 1)) y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [hmid]
    exact this
  have hsum := sum_le_sum fun y (_ : y ∈ univ) => hconc y
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hflip] at hsum
  simp only [sum_zmod_two, hrow]
  linarith

theorem isProbability_uniform : Statements.IsProbability (fun _ : ZMod 2 => (1 : ℝ) / 2) :=
  ⟨fun _ => by norm_num, by rw [sum_zmod_two]; norm_num⟩

theorem capacity_le_uniform (C : Statements.BinaryInputSymmetricChannel 𝒴) :
    Statements.capacity C ≤ Statements.mutualInformation C (fun _ => 1 / 2) := by
  refine csSup_le ⟨_, ⟨⟨fun _ => 1 / 2, isProbability_uniform⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨ν, hν⟩, rfl⟩
  exact mutualInformation_le_uniform C hν

theorem sourceEntropy_uniform (C : Statements.BinaryInputSymmetricChannel 𝒴) :
    sourceEntropy (p := 2) (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) =
      1 - Statements.mutualInformation C (fun _ => 1 / 2) := by
  have hfst : entropyNats (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) Prod.fst = Real.log 2 := by
    have h : ∀ a, law (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) Prod.fst a = 1 / 2 :=
      fun a => law_fst_channel C (fun _ => 1 / 2) a
    unfold entropyNats
    simp only [h]
    rw [sum_zmod_two]
    simp only [negMulLog, one_div, log_inv]
    ring
  have hm : Statements.mutualInformation C (fun _ => 1 / 2) =
      (entropyNats (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) Prod.fst +
        entropyNats (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) Prod.snd -
        entropyNats (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) id) / Real.log 2 := by
    unfold Statements.mutualInformation
    rw [entropy_eq_entropyNats, entropy_eq_entropyNats, entropy_eq_entropyNats]
    ring
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hm, hfst, one_sub_div hl]
  unfold sourceEntropy
  push_cast
  ring
end Capacity

end B0139
