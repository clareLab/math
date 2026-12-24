module

public import B0049.LogConcave.Sections
public import B0049.OneDim.Variance

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

theorem cone_add_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : Set H} (hFconv : Convex ℝ F) (hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F) {x y : H}
    (hx : x ∈ F) (hy : y ∈ F) : x + y ∈ F := by
  have h := hFconv hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  have h2 := hFcone _ h 2 (by norm_num)
  rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
    one_smul] at h2

theorem integral_mul_phi_mul_eq {g : ℝ → ℝ} (hint : Integrable fun t ↦ t * (phi t * g t)) :
    IntegrableOn (fun t ↦ -t * (phi t * g (-t))) (Ioi 0) ∧
      ∫ t, t * (phi t * g t) = ∫ t in Ioi 0, (-t * (phi t * g (-t)) + t * (phi t * g t)) := by
  have hneg : IntegrableOn (fun t ↦ -t * (phi t * g (-t))) (Ioi 0) := by
    refine ((hint.comp_neg (μ := volume)).integrableOn).congr_fun (fun t _ ↦ ?_)
      measurableSet_Ioi
    simp [phi_neg]
  refine ⟨hneg, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  have h1 : ∫ t in Iic 0, t * (phi t * g t) = ∫ t in Ioi 0, -t * (phi t * g (-t)) := by
    have := integral_comp_neg_Iic (f := fun t ↦ -t * (phi t * g (-t))) 0
    simp only [neg_zero, phi_neg, neg_neg] at this
    exact this
  rw [h1, ← integral_add hneg hint.integrableOn]

theorem integral_mul_phi_monotone_nonneg {g : ℝ → ℝ} (hg : Monotone g) (hg0 : ∀ t, 0 ≤ g t)
    (hg1 : ∀ t, g t ≤ 1) : 0 ≤ ∫ t, t * (phi t * g t) := by
  have hint := integrable_pow_mul_phi_mul hg.measurable hg0 hg1 1
  simp only [pow_one] at hint
  rw [(integral_mul_phi_mul_eq hint).2]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
  have : g (-t) ≤ g t := hg (by linarith [show (0 : ℝ) < t from ht])
  have h2 : 0 ≤ t * phi t := mul_nonneg (le_of_lt ht) (phi_nonneg t)
  nlinarith

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

omit [BorelSpace H] in
theorem sectionMass_mono {F : Set H} (hFconv : Convex ℝ F)
    (hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F) {e : H} (he : e ∈ F) :
    Monotone (sectionMass F e) := by
  intro t t' htt'
  unfold sectionMass
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun w hw ↦ ?_)
  simp only [mem_ofPred_eq] at hw ⊢
  have := cone_add_mem hFconv hFcone hw (hFcone e he (t' - t) (by linarith))
  rwa [add_right_comm, ← add_smul, add_sub_cancel] at this

omit [BorelSpace H] in
theorem sectionMass_neg {F : Set H} {e : H} (he : ‖e‖ = 1) (hpos : ∀ y ∈ F, 0 ≤ ⟪e, y⟫)
    {t : ℝ} (ht : t < 0) : sectionMass F e t = 0 := by
  unfold sectionMass
  have : {w : (ℝ ∙ e)ᗮ | t • e + (w : H) ∈ F} = ∅ := by
    ext w
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hw
    have h := hpos _ hw
    have hw0 : ⟪e, (w : H)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
    rw [inner_add_right, hw0, add_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      at h
    linarith
  rw [this, measure_empty, ENNReal.toReal_zero]

theorem inner_moment_nonneg {F : Set H} (hFc : IsClosed F) (hFconv : Convex ℝ F)
    (hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F) {y₀ : H} (hy₀ : y₀ ∈ F) :
    0 ≤ ⟪y₀, ∫ y in F, y ∂stdGaussian H⟫ := by
  rcases eq_or_ne y₀ 0 with rfl | hy0
  · simp
  set e := ‖y₀‖⁻¹ • y₀
  have hn : 0 < ‖y₀‖ := norm_pos_iff.2 hy0
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have heF : e ∈ F := hFcone y₀ hy₀ _ (inv_nonneg.2 hn.le)
  have hy : y₀ = ‖y₀‖ • e := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hid : Integrable (fun y : H ↦ y) ((stdGaussian H).restrict F) :=
    (IsGaussian.integrable_id (μ := stdGaussian H)).integrableOn
  rw [hy, real_inner_smul_left, ← integral_inner hid]
  refine mul_nonneg hn.le ?_
  have hψ : Integrable (fun x ↦ id ⟪e, x⟫) (stdGaussian H) := by
    simpa using (IsGaussian.integrable_id (μ := stdGaussian H)).const_inner e
  rw [show (fun y ↦ ⟪e, y⟫) = fun y ↦ id ⟪e, y⟫ from rfl,
    setIntegral_comp_inner_eq hFc he hψ]
  have hg := sectionMass_mono hFconv hFcone heF
  have := integral_mul_phi_monotone_nonneg hg (sectionMass_nonneg F e) (sectionMass_le_one F e)
  refine le_of_le_of_eq this (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
  simp only [id]
  ring

end B0049
