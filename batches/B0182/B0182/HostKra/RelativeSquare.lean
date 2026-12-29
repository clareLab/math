module

public import B0182.Coupling.Transport
public import B0182.HostKra.CubeIndependence

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory MeasurableSpace Filter

section RelativeProduct

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

theorem integral_mul_condExpKernel_real (μ : Measure Ω) [IsFiniteMeasure μ]
    (F G : Ω → ℝ) (a : Ω) :
    ∫ q, F q.1 * G q.2 ∂((condExpKernel μ m ×ₖ condExpKernel μ m) a) =
      (∫ y, F y ∂condExpKernel μ m a) * ∫ y, G y ∂condExpKernel μ m a := by
  rw [Kernel.prod_apply]
  exact integral_prod_mul F G

theorem integral_relativeProduct_real (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G) {C : ℝ} (hFC : ∀ x, ‖F x‖ ≤ C)
    (hGC : ∀ x, ‖G x‖ ≤ C) :
    ∫ q, F q.1 * G q.2 ∂relativeProduct μ hm = ∫ x, (μ[F | m]) x * (μ[G | m]) x ∂μ := by
  have := isProbabilityMeasure_trim μ hm
  have hFG : Measurable fun q : Ω × Ω => F q.1 * G q.2 :=
    (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  have hbound : ∀ q : Ω × Ω, ‖F q.1 * G q.2‖ ≤ C * C := fun q => by
    rw [norm_mul]
    exact mul_le_mul (hFC _) (hGC _) (norm_nonneg _) ((norm_nonneg _).trans (hFC q.1))
  have hint : Integrable (fun q : Ω × Ω => F q.1 * G q.2)
      (((condExpKernel μ m ×ₖ condExpKernel μ m) ∘ₖ Kernel.const Unit (μ.trim hm)) ()) :=
    Integrable.of_bound hFG.aestronglyMeasurable (C * C) (ae_of_all _ hbound)
  rw [relativeProduct, Measure.comp_eq_comp_const_apply, Kernel.integral_comp hint,
    Kernel.const_apply]
  simp_rw [integral_mul_condExpKernel_real μ F G]
  have hmF : StronglyMeasurable[m] fun a => ∫ y, F y ∂condExpKernel μ m a :=
    hF.stronglyMeasurable.integral_condExpKernel
  have hmG : StronglyMeasurable[m] fun a => ∫ y, G y ∂condExpKernel μ m a :=
    hG.stronglyMeasurable.integral_condExpKernel
  rw [← integral_trim hm (f := fun a =>
    (∫ y, F y ∂condExpKernel μ m a) * ∫ y, G y ∂condExpKernel μ m a) (hmF.mul hmG)]
  have hiF : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hFC)
  have hiG : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ hGC)
  refine integral_congr_ae ?_
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hiF,
    condExp_ae_eq_integral_condExpKernel hm hiG] with x hx hy
  rw [hx, hy]

theorem condExp_comp_snd_ae_eq {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] (ν : Measure Ω) [IsProbabilityMeasure ν] (hm : m ≤ mΩ)
    {a b : Ξ → Ω} (ha : Measurable a) (hb : Measurable b)
    (hab : ρ.map (fun ξ => (a ξ, b ξ)) = relativeProduct ν hm) {F : Ω → ℝ} (hF : Measurable F)
    {C : ℝ} (hFC : ∀ x, ‖F x‖ ≤ C) :
    ρ[F ∘ b | mΩ.comap a] =ᵐ[ρ] ν[F | m] ∘ a := by
  have hpair : Measurable fun ξ => (a ξ, b ξ) := ha.prodMk hb
  have ha' : ρ.map a = ν := by
    have h := congrArg (Measure.map Prod.fst) hab
    rw [Measure.map_map measurable_fst hpair, map_fst_relativeProduct] at h
    exact h
  have hle : mΩ.comap a ≤ mΞ := ha.comap_le
  have hFi : Integrable F ν := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hFC)
  have hFbi : Integrable (F ∘ b) ρ :=
    Integrable.of_bound (hF.comp hb).aestronglyMeasurable C (ae_of_all _ fun x => hFC (b x))
  have hgm : Measurable[m] (ν[F | m]) := stronglyMeasurable_condExp.measurable
  have hgmΩ : Measurable (ν[F | m]) := hgm.mono hm le_rfl
  have hgi : Integrable (ν[F | m] ∘ a) ρ := by
    have h : Integrable (ν[F | m]) (ρ.map a) := by
      rw [ha']
      exact integrable_condExp
    exact h.comp_measurable ha
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hFbi
    (fun s _ _ => hgi.integrableOn) (fun s hs _ => ?_)
    (stronglyMeasurable_condExp.comp_measurable
      ((comap_measurable a).mono le_rfl hm)).aestronglyMeasurable).symm
  obtain ⟨s', hs', rfl⟩ := hs
  have hs'Ω : MeasurableSet[mΩ] s' := hs'
  rw [setIntegral_eq_integral_indicator_one_mul (ha hs'Ω),
    setIntegral_eq_integral_indicator_one_mul (ha hs'Ω)]
  have e1 : ∀ x, (a ⁻¹' s').indicator (fun _ => (1 : ℝ)) x =
      s'.indicator (fun _ => (1 : ℝ)) (a x) := fun x => by
    by_cases hx : a x ∈ s' <;> simp [hx]
  simp only [e1, Function.comp_apply]
  have hind : Measurable (s'.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hs'Ω
  have hL := integral_map (μ := ρ) ha.aemeasurable
    (f := fun y => s'.indicator (fun _ => (1 : ℝ)) y * (ν[F | m]) y)
    (hind.mul hgmΩ).aestronglyMeasurable
  rw [ha'] at hL
  have hR := integral_map (μ := ρ) hpair.aemeasurable
    (f := fun q : Ω × Ω => s'.indicator (fun _ => (1 : ℝ)) q.1 * F q.2)
    ((hind.comp measurable_fst).mul (hF.comp measurable_snd)).aestronglyMeasurable
  rw [hab] at hR
  have hM : ∫ y, s'.indicator (fun _ => (1 : ℝ)) y * (ν[F | m]) y ∂ν =
      ∫ q, s'.indicator (fun _ => (1 : ℝ)) q.1 * F q.2 ∂relativeProduct ν hm := by
    rw [integral_mul_condExp_eq_integral_condExp_mul hm
      (integrable_indicator_one_mul hs'Ω integrable_condExp) ((integrable_const 1).indicator hs'Ω),
      integral_relativeProduct_real ν hm hind hF (C := max 1 C)
        (fun x => (by by_cases hx : x ∈ s' <;> simp [hx] : ‖s'.indicator (fun _ => (1 : ℝ)) x‖ ≤
          1).trans (le_max_left _ _)) (fun x => (hFC x).trans (le_max_right _ _))]
  rw [← hL, hM, hR]

end RelativeProduct

section Projection

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {ν : Measure Ω}
  [IsFiniteMeasure ν]

theorem ae_eq_of_condExp_ae_eq_of_integral_mul_self_eq (hm : m ≤ mΩ) {H K : Ω → ℝ} {C : ℝ}
    (hK : StronglyMeasurable[m] K) (hHK : ν[H | m] =ᵐ[ν] K) (hb1 : ∀ᵐ x ∂ν, |H x| ≤ C)
    (hb2 : ∀ᵐ x ∂ν, |K x| ≤ C) (hHi : Integrable H ν)
    (hsq : ∫ x, H x * H x ∂ν = ∫ x, K x * K x ∂ν) : H =ᵐ[ν] K := by
  have hKi : Integrable K ν := integrable_condExp.congr hHK
  have hn1 : ∀ᵐ x ∂ν, ‖H x‖ ≤ C := by
    filter_upwards [hb1] with x hx
    rwa [Real.norm_eq_abs]
  have hn2 : ∀ᵐ x ∂ν, ‖K x‖ ≤ C := by
    filter_upwards [hb2] with x hx
    rwa [Real.norm_eq_abs]
  have hHH : Integrable (fun x => H x * H x) ν := hHi.bdd_mul hHi.aestronglyMeasurable hn1
  have hKK : Integrable (fun x => K x * K x) ν := hKi.bdd_mul hKi.aestronglyMeasurable hn2
  have hKH : Integrable (fun x => K x * H x) ν := hHi.bdd_mul hKi.aestronglyMeasurable hn2
  have hcross : ∫ x, K x * H x ∂ν = ∫ x, K x * K x ∂ν := by
    rw [integral_mul_eq_integral_mul_condExp hm hK hKH hHi]
    exact integral_congr_ae (by filter_upwards [hHK] with x hx; rw [hx])
  have h1 : Integrable (fun x => H x * H x - 2 * (K x * H x)) ν := hHH.sub (hKH.const_mul 2)
  have hsub : ∫ x, (H x - K x) ^ 2 ∂ν = 0 := by
    have e : ∀ x, (H x - K x) ^ 2 = H x * H x - 2 * (K x * H x) + K x * K x := fun x => by
      ring
    simp_rw [e]
    rw [integral_add h1 hKK, integral_sub hHH (hKH.const_mul 2), integral_const_mul, hsq,
      hcross]
    ring
  have hint : Integrable (fun x => (H x - K x) ^ 2) ν := by
    have hd : Integrable (fun x => H x - K x) ν := hHi.sub hKi
    have hdn : ∀ᵐ x ∂ν, ‖H x - K x‖ ≤ 2 * C := by
      filter_upwards [hb1, hb2] with x h1 h2
      rw [Real.norm_eq_abs]
      calc |H x - K x| ≤ |H x| + |K x| := abs_sub _ _
        _ ≤ 2 * C := by linarith
    exact (hd.bdd_mul hd.aestronglyMeasurable hdn).congr (ae_of_all _ fun x => by ring)
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).1 hsub
  filter_upwards [hzero] with x hx
  simpa [sub_eq_zero] using hx

end Projection

section Factor

variable {Γ Ω Ω' : Type*} [AddCommGroup Γ] [AddAction Γ Ω] [AddAction Γ Ω']
  [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] [StandardBorelSpace Ω]
  [StandardBorelSpace Ω'] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ν' : Measure Ω'} [IsProbabilityMeasure ν']
  [Countable Γ] [MeasurableConstVAdd Γ Ω] [MeasurableConstVAdd Γ Ω']
  [VAddInvariantMeasure Γ Ω ν] [VAddInvariantMeasure Γ Ω' ν'] (E : ℕ → AddSubgroup Γ)
  [∀ n, Fintype (E n)] (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

omit [StandardBorelSpace Ω] [StandardBorelSpace Ω'] [Countable Γ] [MeasurableConstVAdd Γ Ω]
  [MeasurableConstVAdd Γ Ω'] in
theorem comap_invariantSigma_le {p : Ω → Ω'} (hp : Measurable p)
    (hc : ∀ (γ : Γ) x, p (γ +ᵥ x) = γ +ᵥ p x) :
    (invariantSigma Γ mΩ').comap p ≤ invariantSigma Γ mΩ := by
  rintro _ ⟨s', hs', rfl⟩
  refine ⟨hp hs'.1, fun γ => Set.ext fun x => ?_⟩
  show p (γ +ᵥ x) ∈ s' ↔ p x ∈ s'
  rw [hc]
  exact Set.ext_iff.1 (hs'.2 γ) (p x)

include hE hcover in
theorem map_prodMap_relativeProduct_of_factor {p : Ω → Ω'} (hp : Measurable p)
    (hc : ∀ (γ : Γ) x, p (γ +ᵥ x) = γ +ᵥ p x) (hν : ν.map p = ν') :
    (relativeProduct ν (invariantSigma_le Γ mΩ)).map (Prod.map p p) =
      relativeProduct ν' (invariantSigma_le Γ mΩ') :=
  map_prodMap_relativeProduct_of_integral hp hp fun s t hs ht =>
    integral_relativeProduct_comp_of_map_eq E hE hcover hp hc hν
      (measurable_const.indicator hs) (measurable_const.indicator ht)
      (norm_indicator_one_le s) (norm_indicator_one_le t)

include hE hcover in
theorem condExp_comp_invariantSigma_ae_eq {p : Ω → Ω'} (hp : Measurable p)
    (hc : ∀ (γ : Γ) x, p (γ +ᵥ x) = γ +ᵥ p x) (hν : ν.map p = ν') {f : Ω' → ℝ}
    (hf : Measurable f) {C : ℝ} (hfC : ∀ y, ‖f y‖ ≤ C) :
    ν[f ∘ p | invariantSigma Γ mΩ] =ᵐ[ν] ν'[f | invariantSigma Γ mΩ'] ∘ p := by
  have hIle : invariantSigma Γ mΩ ≤ mΩ := invariantSigma_le Γ mΩ
  have hI'le : invariantSigma Γ mΩ' ≤ mΩ' := invariantSigma_le Γ mΩ'
  have hle := comap_invariantSigma_le (Γ := Γ) hp hc
  have hcle : (invariantSigma Γ mΩ').comap p ≤ mΩ := (comap_mono hI'le).trans hp.comap_le
  have hfi : Integrable f ν' := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hfC)
  have hfi' : Integrable f (ν.map p) := by
    rw [hν]
    exact hfi
  have hKc : ν'[f | invariantSigma Γ mΩ'] ∘ p =ᵐ[ν]
      ν[f ∘ p | (invariantSigma Γ mΩ').comap p] := by
    have h := condExp_comp_comap_ae_eq (μ := ν) hp hI'le hfi'
    rw [hν] at h
    exact h.symm
  have hb2 : ∀ᵐ x ∂ν, |(ν'[f | invariantSigma Γ mΩ'] ∘ p) x| ≤ C := by
    have h := ae_bdd_abs_condExp_of_ae_bdd_abs (μ := ν') (m := invariantSigma Γ mΩ') (f := f)
      (R := C) (ae_of_all _ fun x => by rw [← Real.norm_eq_abs]; exact hfC x)
    have h' : ∀ᵐ x ∂(ν.map p), |(ν'[f | invariantSigma Γ mΩ']) x| ≤ C := by
      rw [hν]
      exact h
    exact ae_of_ae_map hp.aemeasurable h'
  refine ae_eq_of_condExp_ae_eq_of_integral_mul_self_eq hcle
    (stronglyMeasurable_condExp.comp_measurable (comap_measurable p))
    ((condExp_condExp_of_le hle hIle).trans hKc.symm)
    (ae_bdd_abs_condExp_of_ae_bdd_abs (f := f ∘ p) (R := C) (ae_of_all _ fun x => by
      rw [← Real.norm_eq_abs]; exact hfC (p x))) hb2 integrable_condExp ?_
  have h1 := integral_relativeProduct_real ν hIle (hf.comp hp) (hf.comp hp) (C := C)
    (fun x => hfC (p x)) (fun x => hfC (p x))
  have h2 := integral_relativeProduct_real ν' hI'le hf hf hfC hfC
  have h3 := integral_map (μ := relativeProduct ν hIle) (hp.prodMap hp).aemeasurable
    (f := fun q : Ω' × Ω' => f q.1 * f q.2)
    ((hf.comp measurable_fst).mul (hf.comp measurable_snd)).aestronglyMeasurable
  rw [map_prodMap_relativeProduct_of_factor E hE hcover hp hc hν] at h3
  have h4 := integral_map (μ := ν) hp.aemeasurable
    (f := fun y => (ν'[f | invariantSigma Γ mΩ']) y * (ν'[f | invariantSigma Γ mΩ']) y)
    ((stronglyMeasurable_condExp.measurable.mono hI'le le_rfl).mul
      (stronglyMeasurable_condExp.measurable.mono hI'le le_rfl)).aestronglyMeasurable
  rw [hν] at h4
  rw [← h1]
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd] at h3 h4 ⊢
  rw [← h3, h2, h4]

end Factor

end B0182
