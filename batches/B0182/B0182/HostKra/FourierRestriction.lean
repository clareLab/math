module

public import B0182.HostKra.FourierProduct
public import B0182.HostKra.RelativeSquare

@[expose] public section

namespace B0182

open MeasureTheory Filter Finset MeasurableSpace
open scoped BigOperators

section Coordinates

variable {S Ω : Type*}

theorem coordinateSigma_le_of_le {m₁ m₂ : MeasurableSpace Ω} (h : m₁ ≤ m₂) (T : Set S) :
    @coordinateSigma S Ω m₁ T ≤ @coordinateSigma S Ω m₂ T :=
  iSup₂_mono fun _ _ => MeasurableSpace.comap_mono h

theorem coordinateSigma_eq_generateFrom (m : MeasurableSpace Ω) (T : Set S) :
    @coordinateSigma S Ω m T = generateFrom (piiUnionInter
      (fun v => {s | MeasurableSet[MeasurableSpace.comap (fun x : S → Ω => x v) m] s}) T) :=
  (generateFrom_piiUnionInter_measurableSet _ T).symm

theorem isPiSystem_coordinateSigma (m : MeasurableSpace Ω) (T : Set S) :
    IsPiSystem (piiUnionInter
      (fun v => {s | MeasurableSet[MeasurableSpace.comap (fun x : S → Ω => x v) m] s}) T) :=
  isPiSystem_piiUnionInter _ (fun v =>
    @isPiSystem_measurableSet _ (MeasurableSpace.comap (fun x : S → Ω => x v) m)) T

theorem univ_mem_piiUnionInter {α ι : Type*} (π : ι → Set (Set α)) (T : Set ι) :
    Set.univ ∈ piiUnionInter π T :=
  ⟨∅, by simp, fun _ => Set.univ, by simp, by simp⟩

theorem exists_eq_biInter_of_mem_piiUnionInter (m : MeasurableSpace Ω) {T : Set S}
    {s : Set (S → Ω)} (hs : s ∈ piiUnionInter
      (fun v => {s | MeasurableSet[MeasurableSpace.comap (fun x : S → Ω => x v) m] s}) T) :
    ∃ (t : Finset S) (U : S → Set Ω), ↑t ⊆ T ∧ (∀ v, MeasurableSet[m] (U v)) ∧
      s = ⋂ v ∈ t, (fun x : S → Ω => x v) ⁻¹' U v := by
  classical
  obtain ⟨t, htT, f, hf, rfl⟩ := hs
  have h : ∀ v, ∃ U : Set Ω, MeasurableSet[m] U ∧
      (v ∈ t → (fun x : S → Ω => x v) ⁻¹' U = f v) := by
    intro v
    by_cases hv : v ∈ t
    · obtain ⟨U, hU, e⟩ := MeasurableSpace.measurableSet_comap.1 (hf v hv)
      exact ⟨U, hU, fun _ => e⟩
    · exact ⟨∅, @MeasurableSet.empty Ω m, fun h => absurd h hv⟩
  choose U hU hUf using h
  exact ⟨t, U, htT, hU, Set.iInter₂_congr fun v hv => (hUf v hv).symm⟩

theorem indicator_biInter_preimage_eq_prod [Fintype S] [DecidableEq S] (t : Finset S)
    (U : S → Set Ω) (c : S → Ω) :
    (⋂ v ∈ t, (fun x : S → Ω => x v) ⁻¹' U v).indicator (1 : (S → Ω) → ℂ) c =
      ∏ v, (if v ∈ t then (U v).indicator (1 : Ω → ℂ) else 1) (c v) := by
  by_cases h : ∀ v ∈ t, c v ∈ U v
  · rw [Set.indicator_of_mem (Set.mem_iInter₂.2 h)]
    refine (Finset.prod_eq_one fun v _ => ?_).symm
    by_cases hv : v ∈ t
    · simp [hv, h v hv]
    · simp [hv]
  · push Not at h
    obtain ⟨v, hv, hcv⟩ := h
    rw [Set.indicator_of_notMem fun hc => hcv (Set.mem_iInter₂.1 hc v hv)]
    exact (Finset.prod_eq_zero (mem_univ v) (by simp [hv, hcv])).symm

end Coordinates

section SetIntegral

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

theorem setIntegral_eq_of_isPiSystem {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {p : Set (Set Ω)}
    (hp : IsPiSystem p) (hgen : m = generateFrom p) (huniv : Set.univ ∈ p) {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ s ∈ p, ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ) :
    ∀ s, MeasurableSet[m] s → ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ := by
  have hU := h _ huniv
  rw [setIntegral_univ, setIntegral_univ] at hU
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ) hgen hp (by simp)
    (fun s hs => h s hs) ?_ ?_
  · intro s hs ih
    rw [setIntegral_compl (hm s hs) hf, setIntegral_compl (hm s hs) hg, hU, ih]
  · intro F hd hFm ih
    rw [integral_iUnion (fun i => hm _ (hFm i)) hd hf.integrableOn,
      integral_iUnion (fun i => hm _ (hFm i)) hd hg.integrableOn]
    exact tsum_congr ih

theorem setIntegral_eq_integral_indicator_one_mul_complex {s : Set Ω} (hs : MeasurableSet s)
    (g : Ω → ℂ) : ∫ x in s, g x ∂μ = ∫ x, s.indicator (1 : Ω → ℂ) x * g x ∂μ := by
  rw [← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

end SetIntegral

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem exists_condExp_indicator_rectangle_fourierSigma (n : ℕ)
    (T : Set (Fin (n + 1) → Bool)) (t : Finset (Fin (n + 1) → Bool))
    (ht : ↑t ⊆ T)
    (U : (Fin (n + 1) → Bool) → Set X) (hU : ∀ v, MeasurableSet (U v)) :
    ∃ φ : ((Fin (n + 1) → Bool) → X) → ℝ,
      StronglyMeasurable[@coordinateSigma _ X (fourierSigma Γ μ n) T] φ ∧
      (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))[
          (⋂ v ∈ t, (fun c : (Fin (n + 1) → Bool) → X => c v) ⁻¹' U v).indicator
            fun _ => (1 : ℝ) | @coordinateSigma _ X (fourierSigma Γ μ n) Set.univ]
        =ᵐ[(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))] φ := by
  classical
  set ν := (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) with hν
  set R := ⋂ v ∈ t, (fun c : (Fin (n + 1) → Bool) → X => c v) ⁻¹' U v with hR
  have hFle : fourierSigma Γ μ n ≤ mX := fourierSigma_le Γ μ n
  have hGle : @coordinateSigma (Fin (n + 1) → Bool) X (fourierSigma Γ μ n) Set.univ ≤
      MeasurableSpace.pi := (coordinateSigma_le_of_le hFle _).trans (coordinateSigma_le _)
  have hRm : MeasurableSet R :=
    Finset.measurableSet_biInter t fun v _ => measurable_pi_apply v (hU v)
  let f : (Fin (n + 1) → Bool) → X → ℂ := fun v => if v ∈ t then (U v).indicator 1 else 1
  have hf : ∀ v, Measurable (f v) := fun v => by
    by_cases hv : v ∈ t
    · simp only [f, hv, ↓reduceIte]
      exact measurable_const.indicator (hU v)
    · simp only [f, hv, ↓reduceIte]
      exact measurable_const
  have hf1 : ∀ v x, ‖f v x‖ ≤ 1 := fun v x => by
    by_cases hv : v ∈ t
    · simp only [f, hv, ↓reduceIte]
      exact norm_indicator_one_le _ _
    · simp [f, hv]
  have hP0 : ∀ v, ∃ P : X → ℂ, Measurable[fourierSigma Γ μ n] P ∧ (∀ x, ‖P x‖ ≤ 1) ∧
      (μ : Measure X)[f v | fourierSigma Γ μ n] =ᵐ[(μ : Measure X)] P ∧ (v ∉ t → P = 1) := by
    intro v
    by_cases hv : v ∈ t
    · obtain ⟨P, h1, h2, h3⟩ := exists_bounded_condExp_fourierSigma (Γ := Γ) μ n (hf1 v)
      exact ⟨P, h1, h2, h3, fun h => absurd hv h⟩
    · refine ⟨fun _ => 1, measurable_const, fun _ => by simp, ?_, fun _ => rfl⟩
      have e : f v = fun _ => (1 : ℂ) := by
        simp only [f, hv, ↓reduceIte]
        rfl
      rw [e, condExp_const hFle]
  choose P hP hP1 hfP hPt using hP0
  set Q : ((Fin (n + 1) → Bool) → X) → ℂ := fun c => ∏ v, P v (c v) with hQdef
  have hQm : Measurable[@coordinateSigma _ X (fourierSigma Γ μ n) T] Q := by
    refine Finset.measurable_prod _ fun v _ => ?_
    by_cases hv : v ∈ t
    · exact (hP v).comp
        (@measurable_coordinateSigma_apply _ X (fourierSigma Γ μ n) _ v (ht hv))
    · rw [hPt v hv]
      exact measurable_const
  have hQi : Integrable Q ν := integrable_prod_apply (fun v => (hP v).mono hFle le_rfl) hP1
  have hRi : Integrable (R.indicator (1 : ((Fin (n + 1) → Bool) → X) → ℂ)) ν :=
    (integrable_const (1 : ℂ)).indicator hRm
  have hc : Q =ᵐ[ν] ν[R.indicator (1 : ((Fin (n + 1) → Bool) → X) → ℂ) |
      @coordinateSigma _ X (fourierSigma Γ μ n) Set.univ] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hGle hRi (fun s _ _ => hQi.integrableOn) ?_
      ((hQm.stronglyMeasurable.mono
        (@coordinateSigma_mono _ X (fourierSigma Γ μ n) _ _
          (Set.subset_univ T))).aestronglyMeasurable)
    intro s hs _
    refine setIntegral_eq_of_isPiSystem hGle
      (isPiSystem_coordinateSigma (fourierSigma Γ μ n) Set.univ)
      (coordinateSigma_eq_generateFrom (fourierSigma Γ μ n) _)
      (univ_mem_piiUnionInter _ _) hQi hRi ?_ s hs
    intro s' hs'
    obtain ⟨t', W, -, hW, rfl⟩ := exists_eq_biInter_of_mem_piiUnionInter
      (fourierSigma Γ μ n) hs'
    have hWm : MeasurableSet (⋂ v ∈ t', (fun c : (Fin (n + 1) → Bool) → X => c v) ⁻¹' W v) :=
      Finset.measurableSet_biInter t' fun v _ => measurable_pi_apply v (hFle _ (hW v))
    let g : (Fin (n + 1) → Bool) → X → ℂ := fun v => if v ∈ t' then (W v).indicator 1 else 1
    have hg : ∀ v, Measurable[fourierSigma Γ μ n] (g v) := fun v => by
      by_cases hv : v ∈ t'
      · simp only [g, hv, ↓reduceIte]
        exact measurable_const.indicator (hW v)
      · simp only [g, hv, ↓reduceIte]
        exact measurable_const
    have hg1 : ∀ v x, ‖g v x‖ ≤ 1 := fun v x => by
      by_cases hv : v ∈ t'
      · simp only [g, hv, ↓reduceIte]
        exact norm_indicator_one_le _ _
      · simp [g, hv]
    rw [setIntegral_eq_integral_indicator_one_mul_complex hWm,
      setIntegral_eq_integral_indicator_one_mul_complex hWm]
    have e1 : ∀ c : (Fin (n + 1) → Bool) → X,
        (⋂ v ∈ t', (fun c : (Fin (n + 1) → Bool) → X => c v) ⁻¹' W v).indicator 1 c * Q c =
          ∏ v, P v (c v) * g v (c v) := fun c => by
      rw [indicator_biInter_preimage_eq_prod, hQdef, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => mul_comm _ _
    have e2 : ∀ c : (Fin (n + 1) → Bool) → X,
        (⋂ v ∈ t', (fun c : (Fin (n + 1) → Bool) → X => c v) ⁻¹' W v).indicator 1 c *
          R.indicator 1 c = ∏ v, f v (c v) * g v (c v) := fun c => by
      rw [indicator_biInter_preimage_eq_prod, hR, indicator_biInter_preimage_eq_prod,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => mul_comm _ _
    rw [integral_congr_ae (ae_of_all _ e1), integral_congr_ae (ae_of_all _ e2)]
    exact (integral_prod_cubeMeasure_mul_eq_condExp μ E hE hcover n f P g hf hf1 hP hP1 hfP hg
      hg1).symm
  have hRr : Integrable (R.indicator fun _ => (1 : ℝ)) ν := (integrable_const 1).indicator hRm
  have hT := Complex.ofRealCLM.comp_condExp_comm
    (m := @coordinateSigma _ X (fourierSigma Γ μ n) Set.univ) hRr
  have e : (Complex.ofRealCLM ∘ R.indicator fun _ => (1 : ℝ)) =
      R.indicator (1 : ((Fin (n + 1) → Bool) → X) → ℂ) := by
    funext c
    by_cases hc : c ∈ R <;> simp [hc]
  rw [e] at hT
  refine ⟨fun c => (Q c).re, (Complex.measurable_re.comp hQm).stronglyMeasurable, ?_⟩
  filter_upwards [hT, hc] with c h1 h2
  have h3 := congrArg Complex.re (h1.trans h2.symm)
  simpa using h3

end B0182
