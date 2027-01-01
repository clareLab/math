module

public import B0198.Arithmetic.ModulusLog

public section

namespace B0198.Arithmetic

open Filter
open scoped Topology

theorem excluded_modulus_bound (K : Type*) [Field K] [NumberField K] (D : ℝ) :
    ∃ B : ℝ, ∀ᶠ b : ℝ in atTop, ∀ m : IntegralIdeal K,
      Real.log (idealNorm m) ≤ D * b ^ 9 → excludedReciprocals m ≤ B + 9 * Real.log b := by
  obtain ⟨B, _, h⟩ := mertens_exp_pow K 9 (by decide)
  refine ⟨B + D, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with b hb hp
  intro m hm
  have hh := excludedReciprocals_le m (pow_pos hp 9)
  have he := (div_le_iff₀ (pow_pos hp 9)).mpr hm
  norm_num at hb
  linarith

universe u v

theorem jointReciprocals_of_negative (h : Statements.NegativeReciprocals.{v}) :
    Statements.JointReciprocals.{u,v} := by
  intro F K _ _ _ _ _ _ _ D hd
  obtain ⟨C, hc, hχ⟩ := h K
  obtain ⟨A, _, ha⟩ := negative_projection F K
  obtain ⟨B, hb⟩ := excluded_modulus_bound K D
  obtain ⟨E, _, he⟩ := mertens_exp_pow F 8 (by decide)
  obtain ⟨M, _, hm⟩ := mertens F
  let d : ℝ := Module.finrank F K
  have hn : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have ht : Tendsto (fun b : ℝ => Real.exp (Real.exp (b / 2))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  have hl := affine_log_le_quarter (C * (1 + Real.log (2 + D)) + B + 2 * A + 2 * d * E)
    (9 * C + 9 + 16 * d)
  filter_upwards [hb, he, hl, ht.eventually (eventually_ge_atTop 3),
    eventually_ge_atTop 1, eventually_ge_atTop (2 * M)] with b hb he hl hy hp hM
  intro χ hne hq hmod
  let Y := Real.exp (Real.exp (b / 2))
  let Z := Real.exp (b ^ 8)
  let P := detects (F := F) χ
  have hY : Real.log (Real.log Y) = b / 2 := by simp [Y]
  have h1 := hχ χ hne hq Y hy
  rw [hY] at h1
  have h2 := mul_le_mul_of_nonneg_left (modulus_log_bound χ.modulus hd hp hmod) hc.le
  have h3 := ha χ Y (Real.exp_pos _).le
  have h4 := hb χ.modulus hmod
  norm_num at he
  have h5 := mul_le_mul_of_nonneg_left ((reciprocalSum_le P Z).trans he) hn.le
  have h6 := (abs_le.mp (hm Y hy)).2
  rw [hY] at h6
  change b / (8 * d) ≤ reciprocalSum P Y - reciprocalSum P Z ∧
    reciprocalSum P Y - reciprocalSum P Z ≤ b
  constructor
  · rw [div_le_iff₀ (by positivity)]
    change _ ≤ d * reciprocalSum P Y + A at h3
    linarith only [h1, h2, h3, h4, h5, hl]
  · linarith only [h6, hM, reciprocalSum_le P Y, reciprocalSum_nonneg P Z]

end B0198.Arithmetic
