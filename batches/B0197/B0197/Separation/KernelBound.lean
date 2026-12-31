module

public import B0197.Separation.RectangleTerms

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set Metric
open scoped ZeroAtInfty

noncomputable section

variable {k l : ℕ} [Fact (0 < l)]

omit [Fact (0 < l)] in
theorem norm_partner_le {v : Fin l ⊕ Fin l → ℝ} (hv : 1 / 2 ≤ ‖v‖) :
    ‖horizCoord (symplecticPartner (horizVector v))‖ ≤ 2 := by
  have h1 : 1 / 2 ≤ horizNorm (horizVector v) := hv.trans (norm_le_horizNorm_horizVector v)
  have h0 : horizNorm (horizVector v) ≠ 0 := by linarith
  refine (norm_horizCoord_le _).trans ?_
  rw [horizNorm_symplecticPartner h0]
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

theorem tableDensity_le_mass (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (g₀ : Heis l) (ξ : Fin l ⊕ Fin l → ℝ) (χ : C(TableSpace k, ℝ)) {c : ℝ} (hc : ‖ξ‖ ≤ c) :
    tableDensity Ξ ξ χ g₀ ≤
      Fintype.card (Fin l ⊕ Fin l) * c * ∫ y, |χ y| ∂(pointMeasure Ξ g₀) := by
  have hc0 : 0 ≤ c := (norm_nonneg ξ).trans hc
  rw [tableDensity_eq_integral, ← integral_const_mul]
  have hχi : Integrable (fun y => |χ y|) (pointMeasure Ξ g₀) :=
    Integrable.of_bound (continuous_abs.comp χ.continuous).aestronglyMeasurable ‖χ‖
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_abs]
        exact (Real.norm_eq_abs _).symm.trans_le (χ.norm_coe_le_norm y))
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity)
    (hχi.const_mul _) (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (norm_matrixApply_le (norm_tableMatrix_le Ξ g₀) ξ y).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))

theorem sum_tableDensity_partner_le (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (g₀ : Heis l) {P : ℕ} {vs : ℕ → Fin l ⊕ Fin l → ℝ} {χs : ℕ → C(TableSpace k, ℝ)}
    (hvs : ∀ p < P, 1 / 2 ≤ ‖vs p‖)
    (hmass : ∑ p ∈ Finset.range P, ∫ y, |χs p y| ∂(pointMeasure Ξ g₀) ≤
      (pointMeasure Ξ g₀).real univ + 1) :
    ∑ p ∈ Finset.range P,
      tableDensity Ξ (horizCoord (symplecticPartner (horizVector (vs p)))) (χs p) g₀ ≤
        Fintype.card (Fin l ⊕ Fin l) * 2 * ((pointMeasure Ξ g₀).real univ + 1) := by
  calc ∑ p ∈ Finset.range P,
        tableDensity Ξ (horizCoord (symplecticPartner (horizVector (vs p)))) (χs p) g₀
      ≤ ∑ p ∈ Finset.range P,
        Fintype.card (Fin l ⊕ Fin l) * 2 * ∫ y, |χs p y| ∂(pointMeasure Ξ g₀) :=
        Finset.sum_le_sum fun p hp =>
          tableDensity_le_mass Ξ g₀ _ _ (norm_partner_le (hvs p (Finset.mem_range.1 hp)))
    _ ≤ Fintype.card (Fin l ⊕ Fin l) * 2 * ((pointMeasure Ξ g₀).real univ + 1) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hmass (by positivity)

theorem sum_tableDensity_le (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (g₀ : Heis l) {P : ℕ} {vs : ℕ → Fin l ⊕ Fin l → ℝ} {χs : ℕ → C(TableSpace k, ℝ)} {ε : ℝ}
    (hsel : ∑ p ∈ Finset.range P, ∫ y, |χs p y| * ‖matrixApply (tableMatrix Ξ g₀) (vs p) y‖
      ∂(pointMeasure Ξ g₀) < ε) :
    ∑ p ∈ Finset.range P, tableDensity Ξ (vs p) (χs p) g₀ ≤ ε := by
  simp only [tableDensity_eq_integral]
  exact hsel.le

end

end B0197
