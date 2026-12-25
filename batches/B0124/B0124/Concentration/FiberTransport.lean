module

public import B0124.Concentration.TransportBound
public import B0124.Concentration.TailEstimates

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}

theorem inner_smul_add_coe (hu : ‖u‖ = 1) (t : ℝ) (w : (ℝ ∙ u)ᗮ) :
    ⟪u, t • u + (w : EuclideanSpace ℝ (Fin n))⟫ = t := by
  rw [inner_smul_add_of_mem_orthogonal w.2 t, hu]
  ring

theorem inner_coe_orthogonal (w : (ℝ ∙ u)ᗮ) : ⟪u, (w : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2

theorem exists_orthogonalProjection (hu : ‖u‖ = 1) :
    ∃ P : EuclideanSpace ℝ (Fin n) → (ℝ ∙ u)ᗮ, Measurable P ∧
      ∀ y, (P y : EuclideanSpace ℝ (Fin n)) = y - ⟪u, y⟫ • u := by
  have hmem : ∀ y : EuclideanSpace ℝ (Fin n), y - ⟪u, y⟫ • u ∈ (ℝ ∙ u)ᗮ := fun y ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ y - ⟪u, y⟫ • u := by fun_prop
  exact ⟨fun y ↦ ⟨y - ⟪u, y⟫ • u, hmem y⟩, hm.subtype_mk, fun y ↦ rfl⟩

theorem orthogonalProjection_smul_add (hu : ‖u‖ = 1) {P : EuclideanSpace ℝ (Fin n) → (ℝ ∙ u)ᗮ}
    (hP : ∀ y, (P y : EuclideanSpace ℝ (Fin n)) = y - ⟪u, y⟫ • u) (t : ℝ) (w : (ℝ ∙ u)ᗮ) :
    P (t • u + (w : EuclideanSpace ℝ (Fin n))) = w := by
  apply Subtype.ext
  rw [hP, inner_smul_add_coe hu]
  abel

theorem map_orthogonalProjection (hu : ‖u‖ = 1) {P : EuclideanSpace ℝ (Fin n) → (ℝ ∙ u)ᗮ}
    (hPm : Measurable P) (hP : ∀ y, (P y : EuclideanSpace ℝ (Fin n)) = y - ⟪u, y⟫ • u) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map P = stdGaussian (ℝ ∙ u)ᗮ := by
  have hι : Measurable fun q : ℝ × (ℝ ∙ u)ᗮ ↦ q.1 • u + (q.2 : EuclideanSpace ℝ (Fin n)) := by
    fun_prop
  rw [stdGaussian_split u hu, Measure.map_map hPm hι]
  have e : P ∘ (fun q : ℝ × (ℝ ∙ u)ᗮ ↦ q.1 • u + (q.2 : EuclideanSpace ℝ (Fin n))) =
      Prod.snd := funext fun q ↦ orthogonalProjection_smul_add hu hP q.1 q.2
  rw [e, Measure.map_snd_prod, measure_univ, one_smul]

theorem exists_map_fiber (hu : ‖u‖ = 1) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hp : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    {P : EuclideanSpace ℝ (Fin n) → (ℝ ∙ u)ᗮ} (hPm : Measurable P)
    (hP : ∀ y, (P y : EuclideanSpace ℝ (Fin n)) = y - ⟪u, y⟫ • u) :
    ∃ (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (R : (ℝ ∙ u)ᗮ → (ℝ ∙ u)ᗮ)
      (x : (ℝ ∙ u)ᗮ → ℝ), Measurable T ∧ Measurable R ∧
      (∀ w, x w = (gaussianReal 0 1).real {t : ℝ | t • u + (w : EuclideanSpace ℝ (Fin n)) ∈ A} /
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real A) ∧
      IsBoundedProbabilityDensity (stdGaussian (ℝ ∙ u)ᗮ) x ∧
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map T =
        ENNReal.ofReal ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A)⁻¹ •
          (stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A ∧
      (∀ y, T y - ⟪u, T y⟫ • u = R (P y)) ∧
      Integrable (fun w ↦ ‖R w - w‖ ^ 2) (stdGaussian (ℝ ∙ u)ᗮ) ∧
      ∫ w, ‖R w - w‖ ^ 2 ∂stdGaussian (ℝ ∙ u)ᗮ ≤
        2 * ∫ w, x w * log (x w) ∂stdGaussian (ℝ ∙ u)ᗮ := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n)) with hγ
  set p := γ.real A with hpdef
  set ι : ℝ × (ℝ ∙ u)ᗮ → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ q.1 • u + (q.2 : EuclideanSpace ℝ (Fin n)) with hιdef
  have hι : Measurable ι := by fun_prop
  have hsplit : γ = ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)).map ι :=
    stdGaussian_split u hu
  have hιA : MeasurableSet (ι ⁻¹' A) := hι hA
  have hγS : ∀ S, MeasurableSet S → γ S = ∫⁻ w, gaussianReal 0 1
      ((fun t : ℝ ↦ (t, w)) ⁻¹' (ι ⁻¹' S)) ∂stdGaussian (ℝ ∙ u)ᗮ := fun S hS ↦ by
    rw [hsplit, Measure.map_apply hι hS, Measure.prod_apply_symm (hι hS)]
  set F : (ℝ ∙ u)ᗮ → Set ℝ := fun w ↦ (fun t : ℝ ↦ (t, w)) ⁻¹' (ι ⁻¹' A) with hFdef
  have hFm : ∀ w, MeasurableSet (F w) := fun w ↦ measurable_prodMk_right hιA
  set m : (ℝ ∙ u)ᗮ → ℝ := fun w ↦ (gaussianReal 0 1).real (F w) with hmdef
  have hmm : Measurable m :=
    (measurable_measure_prodMk_right (μ := gaussianReal 0 1) hιA).ennreal_toReal
  have hm0 : ∀ w, 0 ≤ m w := fun w ↦ measureReal_nonneg
  have hm1 : ∀ w, m w ≤ 1 := fun w ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hFfin : ∀ w, gaussianReal 0 1 (F w) = ENNReal.ofReal (m w) := fun w ↦
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hpint : ∫ w, m w ∂stdGaussian (ℝ ∙ u)ᗮ = p := by
    rw [hpdef, measureReal_def, hγS A hA, ← integral_toReal
      (measurable_measure_prodMk_right (μ := gaussianReal 0 1) hιA).aemeasurable
      (ae_of_all _ fun w ↦ measure_lt_top _ _)]
    rfl
  set x : (ℝ ∙ u)ᗮ → ℝ := fun w ↦ m w / p with hxdef
  have hx : IsBoundedProbabilityDensity (stdGaussian (ℝ ∙ u)ᗮ) x := by
    refine ⟨hmm.div_const p, fun w ↦ div_nonneg (hm0 w) hp.le, ⟨p⁻¹, fun w ↦ ?_⟩, ?_⟩
    · show m w / p ≤ p⁻¹
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 hp.le) (hm1 w)
    · show ∫ w, m w / p ∂stdGaussian (ℝ ∙ u)ᗮ = 1
      rw [integral_div, hpint, div_self hp.ne']
  obtain ⟨R, hRm, hRmap, hRint, hRcost⟩ := exists_map_sq_le_two_mul_entropy hx
  obtain ⟨f, hfdef⟩ : ∃ f : (ℝ ∙ u)ᗮ → ℝ → ℝ≥0∞, ∀ w t, f w t =
      if m w = 0 then 1 else ENNReal.ofReal (m w)⁻¹ * (ι ⁻¹' A).indicator 1 (t, w) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hfm : Measurable (Function.uncurry f) := by
    have e : Function.uncurry f = fun q : (ℝ ∙ u)ᗮ × ℝ ↦ if m q.1 = 0 then (1 : ℝ≥0∞) else
        ENNReal.ofReal (m q.1)⁻¹ * (ι ⁻¹' A).indicator 1 (q.2, q.1) :=
      funext fun q ↦ hfdef q.1 q.2
    rw [e]
    exact Measurable.ite (measurableSet_eq_fun (hmm.comp measurable_fst) measurable_const)
      measurable_const ((hmm.comp measurable_fst).inv.ennreal_ofReal.mul
        ((measurable_one.indicator hιA).comp (measurable_snd.prodMk measurable_fst)))
  obtain ⟨κ, hκdef⟩ : ∃ κ : Kernel (ℝ ∙ u)ᗮ ℝ,
      κ = Kernel.withDensity (Kernel.const (ℝ ∙ u)ᗮ (gaussianReal 0 1)) f := ⟨_, rfl⟩
  have hκ : ∀ w, κ w = (gaussianReal 0 1).withDensity (f w) := fun w ↦ by
    rw [hκdef, Kernel.withDensity_apply _ hfm, Kernel.const_apply]
  have hκS : ∀ w (S : Set ℝ), MeasurableSet S → m w ≠ 0 →
      κ w S = ENNReal.ofReal (m w)⁻¹ * gaussianReal 0 1 (F w ∩ S) := by
    intro w S hS hw
    have e : f w = fun t ↦ ENNReal.ofReal (m w)⁻¹ * (F w).indicator 1 t := by
      funext t
      rw [hfdef, ite_eq_right hw]
      by_cases ht : (t, w) ∈ ι ⁻¹' A
      · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ F w from ht)]
        rfl
      · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ F w from ht)]
    rw [hκ, withDensity_apply _ hS]
    simp only [e]
    rw [lintegral_const_mul _ (measurable_one.indicator (hFm w)),
      lintegral_indicator_one (hFm w), Measure.restrict_apply (hFm w)]
  have hκP : ∀ w, IsProbabilityMeasure (κ w) := fun w ↦ by
    by_cases hw : m w = 0
    · have e : f w = 1 := funext fun t ↦ by rw [hfdef, ite_eq_left hw]; rfl
      rw [hκ, e, withDensity_one]
      infer_instance
    · constructor
      rw [hκS w univ MeasurableSet.univ hw, inter_univ, hFfin w,
        ← ENNReal.ofReal_mul (inv_nonneg.2 (hm0 w)), inv_mul_cancel₀ hw, ENNReal.ofReal_one]
  have : IsMarkovKernel κ := ⟨hκP⟩
  set a : (ℝ ∙ u)ᗮ × ℝ → ℝ := fun q ↦ quantile (κ q.1) (B0070.normalCdf q.2) with hadef
  have ha : Measurable a := measurable_quantile_normalCdf_kernel κ
  have hamap : ∀ w, (gaussianReal 0 1).map (fun g ↦ a (w, g)) = κ w :=
    fun w ↦ map_quantile_normalCdf (κ w)
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ a (R (P y), ⟪u, y⟫) • u + (R (P y) : EuclideanSpace ℝ (Fin n)) with hTdef
  have hTm : Measurable T := by
    have h1 : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ (R (P y), ⟪u, y⟫) :=
      (hRm.comp hPm).prodMk (by fun_prop)
    exact ((ha.comp h1).smul_const u).add (measurable_subtype_coe.comp (hRm.comp hPm))
  have hTP : ∀ y, T y - ⟪u, T y⟫ • u = R (P y) := by
    intro y
    have h1 : ⟪u, T y⟫ = a (R (P y), ⟪u, y⟫) := by
      simp only [hTdef]
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
        inner_coe_orthogonal]
      ring
    rw [h1]
    simp only [hTdef]
    abel
  have hTι : ∀ (t : ℝ) (w : (ℝ ∙ u)ᗮ), T (ι (t, w)) = a (R w, t) • u + (R w : _) := by
    intro t w
    simp only [hTdef, hιdef]
    rw [orthogonalProjection_smul_add hu hP, inner_smul_add_coe hu]
  have hmap : γ.map T = ENNReal.ofReal p⁻¹ • γ.restrict A := by
    ext S hS
    rw [Measure.map_apply hTm hS, smul_apply, Measure.restrict_apply hS, smul_eq_mul,
      hγS _ (hTm hS), hγS _ (hS.inter hA)]
    have hS' : MeasurableSet {q : (ℝ ∙ u)ᗮ × ℝ | q.2 • u + (q.1 : EuclideanSpace ℝ (Fin n)) ∈ S} :=
      (by fun_prop : Measurable fun q : (ℝ ∙ u)ᗮ × ℝ ↦
        q.2 • u + (q.1 : EuclideanSpace ℝ (Fin n))) hS
    obtain ⟨Φ, hΦdef⟩ : ∃ Φ : (ℝ ∙ u)ᗮ → ℝ≥0∞,
        ∀ w, Φ w = κ w {s : ℝ | s • u + (w : EuclideanSpace ℝ (Fin n)) ∈ S} := ⟨_, fun _ ↦ rfl⟩
    have hΦm : Measurable Φ := by
      have e : Φ = fun w ↦ κ w (Prod.mk w ⁻¹' {q : (ℝ ∙ u)ᗮ × ℝ |
          q.2 • u + (q.1 : EuclideanSpace ℝ (Fin n)) ∈ S}) := funext fun w ↦ hΦdef w
      rw [e]
      exact Kernel.measurable_kernel_prodMk_left hS'
    have hsl : ∀ w : (ℝ ∙ u)ᗮ,
        MeasurableSet {s : ℝ | s • u + (w : EuclideanSpace ℝ (Fin n)) ∈ S} := fun w ↦
      (by fun_prop : Measurable fun s : ℝ ↦ s • u + (w : EuclideanSpace ℝ (Fin n))) hS
    have h1 : ∀ w, gaussianReal 0 1 ((fun t : ℝ ↦ (t, w)) ⁻¹' (ι ⁻¹' (T ⁻¹' S))) = Φ (R w) := by
      intro w
      have e : (fun t : ℝ ↦ (t, w)) ⁻¹' (ι ⁻¹' (T ⁻¹' S)) = (fun g ↦ a (R w, g)) ⁻¹'
          {s : ℝ | s • u + (R w : EuclideanSpace ℝ (Fin n)) ∈ S} := by
        ext t
        simp only [mem_preimage, mem_ofPred_eq]
        rw [hTι]
      have hga : Measurable fun g ↦ a (R w, g) := ha.comp measurable_prodMk_left
      rw [e, ← Measure.map_apply hga (hsl (R w)), hamap, hΦdef]
    simp_rw [h1]
    rw [← lintegral_map hΦm hRm, hRmap,
      lintegral_withDensity_eq_lintegral_mul _ hx.1.ennreal_ofReal hΦm,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right (μ := gaussianReal 0 1)
        (hι (hS.inter hA)))]
    refine lintegral_congr fun w ↦ ?_
    have hset : (fun t : ℝ ↦ (t, w)) ⁻¹' (ι ⁻¹' (S ∩ A)) =
        F w ∩ {s : ℝ | s • u + (w : EuclideanSpace ℝ (Fin n)) ∈ S} := by
      ext t
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, hFdef, hιdef]
      tauto
    simp only [Pi.mul_apply]
    rw [hset]
    by_cases hw : m w = 0
    · have hx0 : x w = 0 := by simp only [hxdef, hw, zero_div]
      have h0 : gaussianReal 0 1 (F w ∩ {s : ℝ | s • u + (w : EuclideanSpace ℝ (Fin n)) ∈ S}) =
          0 := by
        refine le_antisymm ?_ zero_le
        calc gaussianReal 0 1 (F w ∩ {s : ℝ | s • u + (w : EuclideanSpace ℝ (Fin n)) ∈ S})
            ≤ gaussianReal 0 1 (F w) := measure_mono inter_subset_left
          _ = 0 := by rw [hFfin, hw, ENNReal.ofReal_zero]
      rw [hx0, h0, ENNReal.ofReal_zero, zero_mul, mul_zero]
    · rw [hΦdef, hκS w _ (hsl w) hw, ← mul_assoc,
        ← ENNReal.ofReal_mul (hx.2.1 w)]
      congr 2
      show m w / p * (m w)⁻¹ = p⁻¹
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ hw, one_div]
  exact ⟨T, R, x, hTm, hRm, fun w ↦ rfl, hx, hmap, hTP, hRint, hRcost⟩

theorem correlatedQuadraticForm_add_smul (hu : ‖u‖ = 1) (ρ : ℝ)
    (y z : EuclideanSpace ℝ (Fin n)) (c c' : ℝ) :
    correlatedQuadraticForm ρ (y + c • u) (z + c' • u) =
      correlatedQuadraticForm ρ y z + ρ ^ 2 * (2 * c * ⟪u, y⟫ + c ^ 2) +
        ρ ^ 2 * (2 * c' * ⟪u, z⟫ + c' ^ 2) - 2 * ρ * (c' * ⟪u, y⟫ + c * ⟪u, z⟫ + c * c') := by
  have h := correlatedQuadraticForm_add_sub ρ y z (c • u) (c' • u)
  have e1 : ∀ (k : ℝ) (v : EuclideanSpace ℝ (Fin n)), ⟪v, k • u⟫ = k * ⟪u, v⟫ := fun k v ↦ by
    rw [real_inner_smul_right, real_inner_comm]
  have e2 : ∀ k : ℝ, ‖k • u‖ ^ 2 = k ^ 2 := fun k ↦ by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  have e3 : ⟪c • u, z⟫ = c * ⟪u, z⟫ := real_inner_smul_left _ _ _
  have e4 : ⟪c • u, c' • u⟫ = c * c' := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  simp only [e4, e3] at h
  simp only [e1, e2] at h
  linear_combination h

theorem setIntegral_fiber_ge {θ b₀ : ℝ} (hb₀ : 1 ≤ b₀) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {B : Set ℝ}
    (hB : MeasurableSet B) (hBθ : B ⊆ Ici (θ * b₀)) :
    (gaussianReal 0 1).real B * log ((gaussianReal 0 1).real B / gaussianTail b₀) -
        (log (2 / θ) + θ⁻¹) * (gaussianReal 0 1).real B ≤
      ∫ t in B, b₀ * (b₀ - t) ∂gaussianReal 0 1 := by
  have hid : Integrable (fun s : ℝ ↦ s) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hval : ∫ t in B, b₀ * (b₀ - t) ∂gaussianReal 0 1 =
      b₀ * (b₀ * (gaussianReal 0 1).real B - ∫ t in B, t ∂gaussianReal 0 1) := by
    rw [integral_const_mul, integral_sub (integrable_const b₀).integrableOn hid.integrableOn,
      setIntegral_const, smul_eq_mul]
    ring
  rw [hval]
  rcases (measureReal_nonneg : 0 ≤ (gaussianReal 0 1).real B).lt_or_eq with hm | hm
  · have hmθ : (gaussianReal 0 1).real B ≤ gaussianTail (θ * b₀) := by
      rw [← gaussianReal_real_Ici]
      exact measureReal_mono hBθ
    have hθb : 0 ≤ θ * b₀ := by positivity
    have hhalf : gaussianTail (θ * b₀) ≤ 1 / 2 := by
      rw [← gaussianTail_zero]
      exact antitone_gaussianTail hθb
    obtain ⟨t₀, -, ht₀⟩ := exists_gaussianTail_eq hm (hmθ.trans hhalf)
    have ht₀θ : θ * b₀ ≤ t₀ := le_of_gaussianTail_le (by rw [ht₀]; exact hmθ)
    have hbath := setIntegral_id_le_phi_add hB t₀
    rw [ht₀, sub_self, mul_zero, add_zero] at hbath
    have hA := mul_phi_sub_le hb₀ hθ hθ1 ht₀θ
    rw [ht₀] at hA
    have hb0 : 0 ≤ b₀ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hbath hb0]
  · rw [← hm]
    have h0 : ∫ t in B, t ∂gaussianReal 0 1 = 0 := by
      refine setIntegral_measure_zero _ ?_
      rw [measureReal_def] at hm
      exact (ENNReal.toReal_eq_zero_iff _).1 hm.symm |>.resolve_right (measure_ne_top _ _)
    rw [h0]
    simp

end B0124
