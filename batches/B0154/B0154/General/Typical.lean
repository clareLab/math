module

public import B0154.General.Posterior

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

variable {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype S₄]

def IsJointlyTypical (μ : Ω → ℝ) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄)
    (h r s₁ s₂ : ℝ) (u : S₁) (v : S₂) (a : S₃) (b : S₄) : Prop :=
  0 < law μ (fun ω => (U ω, V ω, A ω, B ω)) (u, v, a, b) ∧
    h ≤ posteriorLogRatio μ U V A B u v a b ∧
    condInfoDensity μ V A U v a u ≤ r ∧ -condInfoDensity μ V A U v a u ≤ r ∧
    condInfoDensity μ U A V u a v ≤ r ∧ -condInfoDensity μ U A V u a v ≤ r ∧
    condInfoDensity μ V B U v b u ≤ r ∧ -condInfoDensity μ V B U v b u ≤ r ∧
    condInfoDensity μ U B V u b v ≤ r ∧ -condInfoDensity μ U B V u b v ≤ r ∧
    jointLogRatio μ U V A B u v a b ≤ s₁ ∧ condSelfInfo μ V U v u ≤ s₂

theorem ite_one_zero_nonneg (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by
  split_ifs <;> norm_num

theorem ite_one_zero_le_one (P : Prop) [Decidable P] : (if P then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

theorem ite_sub_ite_le_one {P Q : Prop} [Decidable Q]
    {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ : ℝ}
    (h : P ∧ Q ∧ x₁ ≤ r₁ ∧ x₂ ≤ r₂ ∧ x₃ ≤ r₃ ∧ x₄ ≤ r₄ ∧ x₅ ≤ r₅ ∧ x₆ ≤ r₆ ∧ x₇ ≤ r₇ ∧
      x₈ ≤ r₈ ∧ x₉ ≤ r₉ ∧ x₁₀ ≤ r₁₀) :
    (if Q then (1 : ℝ) else 0) - (if r₁ < x₁ then 1 else 0) - (if r₂ < x₂ then 1 else 0) -
      (if r₃ < x₃ then 1 else 0) - (if r₄ < x₄ then 1 else 0) - (if r₅ < x₅ then 1 else 0) -
      (if r₆ < x₆ then 1 else 0) - (if r₇ < x₇ then 1 else 0) - (if r₈ < x₈ then 1 else 0) -
      (if r₉ < x₉ then 1 else 0) - (if r₁₀ < x₁₀ then 1 else 0) ≤ 1 := by
  obtain ⟨-, hQ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rw [ite_eq_left hQ, ite_eq_right (not_lt.2 h1), ite_eq_right (not_lt.2 h2),
    ite_eq_right (not_lt.2 h3), ite_eq_right (not_lt.2 h4), ite_eq_right (not_lt.2 h5),
    ite_eq_right (not_lt.2 h6), ite_eq_right (not_lt.2 h7), ite_eq_right (not_lt.2 h8),
    ite_eq_right (not_lt.2 h9), ite_eq_right (not_lt.2 h10)]
  norm_num

theorem ite_sub_ite_nonpos {P Q : Prop} [Decidable Q]
    {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ : ℝ} (hP : P)
    (h : ¬(P ∧ Q ∧ x₁ ≤ r₁ ∧ x₂ ≤ r₂ ∧ x₃ ≤ r₃ ∧ x₄ ≤ r₄ ∧ x₅ ≤ r₅ ∧ x₆ ≤ r₆ ∧ x₇ ≤ r₇ ∧
      x₈ ≤ r₈ ∧ x₉ ≤ r₉ ∧ x₁₀ ≤ r₁₀)) :
    (if Q then (1 : ℝ) else 0) - (if r₁ < x₁ then 1 else 0) - (if r₂ < x₂ then 1 else 0) -
      (if r₃ < x₃ then 1 else 0) - (if r₄ < x₄ then 1 else 0) - (if r₅ < x₅ then 1 else 0) -
      (if r₆ < x₆ then 1 else 0) - (if r₇ < x₇ then 1 else 0) - (if r₈ < x₈ then 1 else 0) -
      (if r₉ < x₉ then 1 else 0) - (if r₁₀ < x₁₀ then 1 else 0) ≤ 0 := by
  have n1 := ite_one_zero_nonneg (r₁ < x₁)
  have n2 := ite_one_zero_nonneg (r₂ < x₂)
  have n3 := ite_one_zero_nonneg (r₃ < x₃)
  have n4 := ite_one_zero_nonneg (r₄ < x₄)
  have n5 := ite_one_zero_nonneg (r₅ < x₅)
  have n6 := ite_one_zero_nonneg (r₆ < x₆)
  have n7 := ite_one_zero_nonneg (r₇ < x₇)
  have n8 := ite_one_zero_nonneg (r₈ < x₈)
  have n9 := ite_one_zero_nonneg (r₉ < x₉)
  have n10 := ite_one_zero_nonneg (r₁₀ < x₁₀)
  have o := ite_one_zero_le_one Q
  simp only [not_and_or, not_le] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd hP h
  · rw [ite_eq_right h]
    linarith
  all_goals
    rw [ite_eq_left h]
    linarith

set_option maxHeartbeats 1000000 in
theorem typical_mass_ge {μ : Ω → ℝ} (hμ : IsLaw μ) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃)
    (B : Ω → S₄) {C h r s₁ s₂ K s β : ℝ} (hE : ErrorTermsLE μ U V A B C) (hh : 0 ≤ h)
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs : 1 ≤ s)
    (hK : ∀ v, (((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card : ℝ) ≤ K)
    (hΔ : h + K * (s * exp (-s)) + s * (β + 4 * (C + 2) / r +
      (condEntropy μ U V + condEntropy μ V U - ingletonDeficit μ U V A B + 1) / s₁ +
        condEntropy μ V U / s₂) ≤ ingletonDeficit μ U V A B) :
    β ≤ ∑ ω, μ ω *
      (if IsJointlyTypical μ U V A B h r s₁ s₂ (U ω) (V ω) (A ω) (B ω) then 1 else 0) := by
  have hpt : ∀ ω, 0 < μ ω →
      (if h ≤ posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) then (1 : ℝ) else 0) -
        (if r < condInfoDensity μ V A U (V ω) (A ω) (U ω) then 1 else 0) -
        (if r < -condInfoDensity μ V A U (V ω) (A ω) (U ω) then 1 else 0) -
        (if r < condInfoDensity μ U A V (U ω) (A ω) (V ω) then 1 else 0) -
        (if r < -condInfoDensity μ U A V (U ω) (A ω) (V ω) then 1 else 0) -
        (if r < condInfoDensity μ V B U (V ω) (B ω) (U ω) then 1 else 0) -
        (if r < -condInfoDensity μ V B U (V ω) (B ω) (U ω) then 1 else 0) -
        (if r < condInfoDensity μ U B V (U ω) (B ω) (V ω) then 1 else 0) -
        (if r < -condInfoDensity μ U B V (U ω) (B ω) (V ω) then 1 else 0) -
        (if s₁ < jointLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) then 1 else 0) -
        (if s₂ < condSelfInfo μ V U (V ω) (U ω) then 1 else 0) ≤
      if IsJointlyTypical μ U V A B h r s₁ s₂ (U ω) (V ω) (A ω) (B ω) then 1 else 0 := by
    intro ω hω
    by_cases hall : IsJointlyTypical μ U V A B h r s₁ s₂ (U ω) (V ω) (A ω) (B ω)
    · rw [ite_eq_left hall]
      exact ite_sub_ite_le_one hall
    · rw [ite_eq_right hall]
      exact ite_sub_ite_nonpos (law_pos hμ.1 (fun ω => (U ω, V ω, A ω, B ω)) hω) hall
  have hsum := sum_mul_le_pos hμ.1 hpt
  simp only [mul_sub, sum_sub_distrib] at hsum
  have hPG := sum_mul_posteriorLogRatio_le μ U V A B hμ hh hs hK
  have hEG := ingletonDeficit_add_le_sum_mul_posteriorLogRatio μ U V A B hμ
  have e1 := condMutualInfo_nonneg hμ U A V
  have e3 := condMutualInfo_nonneg hμ U B V
  have b1 := sum_mul_ite_condInfoDensity_lt hμ V A U hr
  have b2 := sum_mul_ite_neg_condInfoDensity_lt hμ V A U hr
  have b3 := sum_mul_ite_condInfoDensity_lt hμ U A V hr
  have b4 := sum_mul_ite_neg_condInfoDensity_lt hμ U A V hr
  have b5 := sum_mul_ite_condInfoDensity_lt hμ V B U hr
  have b6 := sum_mul_ite_neg_condInfoDensity_lt hμ V B U hr
  have b7 := sum_mul_ite_condInfoDensity_lt hμ U B V hr
  have b8 := sum_mul_ite_neg_condInfoDensity_lt hμ U B V hr
  have c1 : (condMutualInfo μ V A U + 1) / r ≤ (C + 1) / r :=
    (div_le_div_iff_of_pos_right hr).2 (by linarith [hE.2.1])
  have c3 : (condMutualInfo μ U A V + 1) / r ≤ (C + 1) / r :=
    (div_le_div_iff_of_pos_right hr).2 (by linarith [hE.1])
  have c5 : (condMutualInfo μ V B U + 1) / r ≤ (C + 1) / r :=
    (div_le_div_iff_of_pos_right hr).2 (by linarith [hE.2.2.2])
  have c7 : (condMutualInfo μ U B V + 1) / r ≤ (C + 1) / r :=
    (div_le_div_iff_of_pos_right hr).2 (by linarith [hE.2.2.1])
  have hsmax : ∑ ω, μ ω * max (jointLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω)) 0 ≤
      condEntropy μ U V + condEntropy μ V U - ingletonDeficit μ U V A B + 1 := by
    have h1 := sum_mul_max_neg_jointLogRatio_le μ U V A B hμ
    have h2 := sum_mul_jointLogRatio_le μ U V A B hμ
    simp_rw [max_zero_eq_add (jointLogRatio μ U V A B _ _ _ _), mul_add]
    rw [sum_add_distrib]
    linarith
  have b9 : ∑ ω, μ ω * (if s₁ < jointLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) then 1 else 0) ≤
      (condEntropy μ U V + condEntropy μ V U - ingletonDeficit μ U V A B + 1) / s₁ :=
    sum_mul_ite_lt_le hμ _ hs₁ hsmax
  have hwmax : ∑ ω, μ ω * max (condSelfInfo μ V U (V ω) (U ω)) 0 ≤ condEntropy μ V U := by
    rw [← sum_mul_condSelfInfo hμ.1 V U]
    exact le_of_eq (sum_congr rfl fun ω _ => by
      rw [max_eq_left (condSelfInfo_nonneg hμ.1 V U _ _)])
  have b10 : ∑ ω, μ ω * (if s₂ < condSelfInfo μ V U (V ω) (U ω) then 1 else 0) ≤
      condEntropy μ V U / s₂ :=
    sum_mul_ite_lt_le hμ _ hs₂ hwmax
  have hs0 : 0 < s := by linarith
  have key : s * (β + 4 * (C + 2) / r +
      (condEntropy μ U V + condEntropy μ V U - ingletonDeficit μ U V A B + 1) / s₁ +
        condEntropy μ V U / s₂) ≤
      s * ∑ ω, μ ω *
        (if h ≤ posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) then 1 else 0) := by
    linarith
  have hPG' := le_of_mul_le_mul_left key hs0
  have i : 4 * (C + 2) / r = (C + 1) / r + 1 / r + (C + 1) / r + 1 / r + (C + 1) / r + 1 / r +
      (C + 1) / r + 1 / r := by ring
  linarith

end

end B0154
