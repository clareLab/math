module

public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Selberg.FixedPoint

variable {ι : Type*} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

abbrev Ell1 (ι E : Type*) [NormedAddCommGroup E] := lp (fun _ : ι => E) 1

omit [NormedSpace ℝ E] in
theorem ell1_summable_norm (ζ : Ell1 ι E) : Summable fun i => ‖ζ i‖ := by
  have h := (lp.memℓp ζ).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  simpa using h

omit [NormedSpace ℝ E] in
theorem ell1_norm_eq (ζ : Ell1 ι E) : ‖ζ‖ = ∑' i, ‖ζ i‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp

theorem sumMap_summable (φ : ι → E →L[ℝ] G) {M : ℝ} (hφ : ∀ i x, ‖φ i x‖ ≤ M * ‖x‖)
    (ζ : Ell1 ι E) : Summable fun i => φ i (ζ i) :=
  Summable.of_norm_bounded ((ell1_summable_norm ζ).mul_left M) (fun i => hφ i (ζ i))

def sumMap (φ : ι → E →L[ℝ] G) {M : ℝ} (hφ : ∀ i x, ‖φ i x‖ ≤ M * ‖x‖) :
    Ell1 ι E →L[ℝ] G :=
  LinearMap.mkContinuous
    { toFun := fun ζ => ∑' i, φ i (ζ i)
      map_add' := fun ζ η => by
        simp only [lp.coeFn_add, Pi.add_apply, map_add]
        exact (sumMap_summable φ hφ ζ).tsum_add (sumMap_summable φ hφ η)
      map_smul' := fun c ζ => by
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
        exact (sumMap_summable φ hφ ζ).tsum_const_smul c }
    M (fun ζ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [ell1_norm_eq, ← tsum_mul_left]
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hφ i (ζ i))
          ((ell1_summable_norm ζ).mul_left M)
      · exact Summable.tsum_le_tsum (fun i => hφ i (ζ i))
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hφ i (ζ i))
            ((ell1_summable_norm ζ).mul_left M)) ((ell1_summable_norm ζ).mul_left M))

theorem sumMap_apply (φ : ι → E →L[ℝ] G) {M : ℝ} (hφ : ∀ i x, ‖φ i x‖ ≤ M * ‖x‖)
    (ζ : Ell1 ι E) : sumMap φ hφ ζ = ∑' i, φ i (ζ i) := rfl

theorem sumMap_norm_le (φ : ι → E →L[ℝ] G) {M : ℝ} (hφ : ∀ i x, ‖φ i x‖ ≤ M * ‖x‖)
    (ζ : Ell1 ι E) : ‖sumMap φ hφ ζ‖ ≤ M * ‖ζ‖ := by
  rw [sumMap_apply, ell1_norm_eq, ← tsum_mul_left]
  have hs : Summable fun i => M * ‖ζ i‖ := (ell1_summable_norm ζ).mul_left M
  have hs' : Summable fun i => ‖φ i (ζ i)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hφ i (ζ i)) hs
  exact (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum (fun i => hφ i (ζ i)) hs' hs)

open scoped Classical in
def sumMapOf (φ : ι → E →L[ℝ] G) : Ell1 ι E →L[ℝ] G :=
  if h : ∃ M : ℝ, ∀ i x, ‖φ i x‖ ≤ M * ‖x‖ then sumMap φ (Classical.choose_spec h) else 0

theorem sumMapOf_apply (φ : ι → E →L[ℝ] G) {M : ℝ} (hφ : ∀ i x, ‖φ i x‖ ≤ M * ‖x‖)
    (ζ : Ell1 ι E) : sumMapOf φ ζ = ∑' i, φ i (ζ i) := by
  unfold sumMapOf
  rw [dite_eq_left ⟨M, hφ⟩]
  rfl

theorem sumMapOf_norm_le (φ : ι → E →L[ℝ] G) {M : ℝ}
    (hφ : ∀ i x, ‖φ i x‖ ≤ M * ‖x‖) (ζ : Ell1 ι E) : ‖sumMapOf φ ζ‖ ≤ M * ‖ζ‖ := by
  rw [sumMapOf_apply φ hφ]
  exact sumMap_norm_le φ hφ ζ

variable [DecidableEq ι]

theorem sumMapOf_single (φ : ι → E →L[ℝ] G) {M : ℝ} (hφ : ∀ i x, ‖φ i x‖ ≤ M * ‖x‖)
    (i : ι) (x : E) : sumMapOf φ (lp.single (E := fun _ : ι => E) 1 i x) = φ i x := by
  rw [sumMapOf_apply φ hφ, tsum_eq_single i (fun j hj => by
    simp [hj])]
  simp

def weightedSingle (i : ι) (w : ℝ) : E →L[ℝ] Ell1 ι E :=
  w • lp.singleContinuousLinearMap ℝ (fun _ : ι => E) 1 i

theorem weightedSingle_apply (i : ι) (w : ℝ) (x : E) :
    weightedSingle i w x = lp.single (E := fun _ : ι => E) 1 i (w • x) := by
  simp [weightedSingle, lp.singleContinuousLinearMap, lp.single_smul]
  rfl

theorem norm_weightedSingle (i : ι) {w : ℝ} (hw : 0 ≤ w) (x : E) :
    ‖weightedSingle i w x‖ = w * ‖x‖ := by
  rw [weightedSingle_apply, lp.norm_single (by norm_num), norm_smul, Real.norm_of_nonneg hw]

end Selberg.FixedPoint
