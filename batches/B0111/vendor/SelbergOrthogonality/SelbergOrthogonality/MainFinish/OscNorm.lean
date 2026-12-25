module

public import SelbergOrthogonality.MainFinish.Signed
public import SelbergOrthogonality.MainFinish.OscError

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace Selberg.MainFinish

theorem window_continuous {ψ : ℝ → ℝ} (hψ : Continuous ψ) {d : ℝ} (hd : 0 < d) (β Z : ℝ) :
    Continuous (signedWindow d β ψ Z) := by
  have : Continuous fun x : ℝ => x ^ (2 / d) := Real.continuous_rpow_const (by positivity)
  show Continuous fun x : ℝ => (ψ (x / Z) : ℂ) *
    Complex.exp (((-(π * d * x ^ (2 / d) - β)) : ℝ) * Complex.I)
  fun_prop

theorem window_norm_le {ψ : ℝ → ℝ} {M0 : ℝ} (hM0 : ∀ x, |ψ x| ≤ M0) (d β Z x : ℝ) :
    ‖signedWindow d β ψ Z x‖ ≤ M0 := by
  unfold signedWindow
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hM0 _

theorem window_zero {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Ioo 1 2) {d β Z x : ℝ} (hZ : 0 < Z)
    (hx : x ∉ Ioo Z (2 * Z)) : signedWindow d β ψ Z x = 0 :=
  window_eq_zero ((subset_tsupport ψ).trans hsupp) fun h => hx
    ⟨by have := h.1; rwa [lt_div_iff₀ hZ, one_mul] at this,
     by have := h.2; rwa [div_lt_iff₀ hZ] at this⟩

theorem window_measurable {ψ : ℝ → ℝ} (hψ : Continuous ψ) {d : ℝ} (hd : 0 < d) (β Z : ℝ) :
    AEStronglyMeasurable (signedWindow d β ψ Z) (volume.restrict (Ioi 0)) :=
  (window_continuous hψ hd β Z).aestronglyMeasurable

theorem window_weighted_integrable {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : tsupport ψ ⊆ Ioo 1 2) {d : ℝ} (hd : 0 < d) (β : ℝ) {Z : ℝ} (hZ : 0 < Z) (σ : ℝ) :
    IntegrableOn (fun t => ‖signedWindow d β ψ Z t‖ * t ^ (-σ)) (Ioi 0) := by
  have hc : ContinuousOn (fun t => ‖signedWindow d β ψ Z t‖ * t ^ (-σ)) (Icc Z (2 * Z)) :=
    ((window_continuous hψ hd β Z).norm.continuousOn).mul
      (continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hZ ht.1).ne')
  refine (hc.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
    fun t ht => ?_
  rw [window_zero hsupp hZ fun h => ht.2 (Ioo_subset_Icc_self h), norm_zero, zero_mul]

theorem testNorm_window {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Ioo 1 2) {M0 : ℝ}
    (hM0 : ∀ x, |ψ x| ≤ M0) (d β : ℝ) {Z σ : ℝ} (hZ : 0 < Z) (hσ : 0 ≤ σ) :
    testNorm σ (signedWindow d β ψ Z) ≤ M0 * Z ^ (1 - σ) := by
  have hM0' : 0 ≤ M0 := (abs_nonneg _).trans (hM0 0)
  have hsub : Icc Z (2 * Z) ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hZ hx.1
  unfold testNorm
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub fun t ht => by
    rw [window_zero hsupp hZ fun h => ht.2 (Ioo_subset_Icc_self h), norm_zero, zero_mul]]
  have hb : ∀ t ∈ Icc Z (2 * Z), ‖‖signedWindow d β ψ Z t‖ * t ^ (-σ)‖ ≤ M0 * Z ^ (-σ) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hZ ht.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (window_norm_le hM0 d β Z t)
      (rpow_le_rpow_of_nonpos hZ ht.1 (by linarith)) (by positivity) hM0'
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hb).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith), show 2 * Z - Z = Z by ring, mul_assoc,
    show (1 : ℝ) - σ = -σ + 1 by ring, rpow_add_one hZ.ne']

end Selberg.MainFinish
