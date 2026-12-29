module

public import B0182.HostKra.CubeCauchySchwarz
public import B0182.HostKra.CubeCorner
public import B0182.HostKra.CubeFaceIndependence
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

namespace B0182

open MeasureTheory Filter Finset
open scoped BigOperators ComplexConjugate

section PullOut

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ]

theorem integral_mul_eq_zero_of_condExp_eq_zero (hm : m ≤ mΩ) {f H : Ω → ℂ}
    (hf : Integrable f μ) (hH : StronglyMeasurable[m] H) {C : ℝ} (hHC : ∀ x, ‖H x‖ ≤ C)
    (h : μ[f | m] =ᵐ[μ] 0) : ∫ x, f x * H x ∂μ = 0 := by
  have hfH : Integrable (fun x => ContinuousLinearMap.mul ℝ ℂ (f x) (H x)) μ := by
    simp only [ContinuousLinearMap.mul_apply']
    exact (hf.bdd_mul (hH.mono hm).aestronglyMeasurable (ae_of_all _ hHC)).congr
      (ae_of_all _ fun x => mul_comm _ _)
  have h1 := condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ) hH hfH hf
  simp only [ContinuousLinearMap.mul_apply'] at h1
  rw [← integral_condExp hm, integral_congr_ae h1]
  have h2 : (fun x => (μ[f | m]) x * H x) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [h] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae h2, integral_zero]

end PullOut

variable (Γ : Type*) {X : Type*} [AddCommGroup Γ] [mX : MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X]

@[instance_reducible]
def fourierSigma (μ : ProbabilityMeasure X) (d : ℕ) : MeasurableSpace X where
  MeasurableSet' A := MeasurableSet A ∧ ∃ B : Set ((Fin (d + 1) → Bool) → X),
    MeasurableSet[coordinateSigma {fun _ => false}ᶜ] B ∧
      (fun c : (Fin (d + 1) → Bool) → X => c fun _ => false) ⁻¹' A =ᵐ[(cubeMeasure Γ μ (d + 1) :
        Measure ((Fin (d + 1) → Bool) → X))] B
  measurableSet_empty := ⟨MeasurableSet.empty, ∅, (coordinateSigma _).measurableSet_empty,
    Eventually.of_forall fun _ => Iff.rfl⟩
  measurableSet_compl A hA := by
    obtain ⟨hA, B, hB, hAB⟩ := hA
    exact ⟨hA.compl, Bᶜ, hB.compl, hAB.mono fun _ h => not_congr h⟩
  measurableSet_iUnion f hf := by
    choose hf B hB hfB using hf
    refine ⟨MeasurableSet.iUnion hf, ⋃ i, B i, MeasurableSet.iUnion hB, ?_⟩
    rw [Set.preimage_iUnion]
    exact EventuallyEqSet.countable_iUnion hfB

theorem fourierSigma_le (μ : ProbabilityMeasure X) (d : ℕ) : fourierSigma Γ μ d ≤ mX :=
  fun _ h => h.1

variable {Γ} [Countable Γ] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem exists_measurable_fourierSigma_condExp (d : ℕ) {S : Set ((Fin (d + 1) → Bool) → X)}
    (hS : MeasurableSet[coordinateSigma {fun _ => false}ᶜ] S) :
    ∃ r : X → ℝ, Measurable[fourierSigma Γ μ d] r ∧ (∀ x, 0 ≤ r x ∧ r x ≤ 1) ∧
      (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))[S.indicator fun _ => 1 |
        coordinateSigma {fun _ => false}] =ᵐ[(cubeMeasure Γ μ (d + 1) :
          Measure ((Fin (d + 1) → Bool) → X))] fun c => r (c fun _ => false) := by
  set ν := (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X)) with hν
  set o : Fin (d + 1) → Bool := fun _ => false with ho
  have hSi : Integrable (S.indicator fun _ => (1 : ℝ)) ν := integrable_indicator_one hS
  have hkey := aestronglyMeasurable_condExp_cubeMeasure_zero μ E hE hcover
    (stronglyMeasurable_indicator_one hS) hSi
  set q := ν[S.indicator fun _ => (1 : ℝ) | coordinateSigma {o}] with hq
  have hqm : Measurable[coordinateSigma {o}] q := stronglyMeasurable_condExp.measurable
  obtain ⟨b, hb, eb⟩ :=
    Measurable.exists_eq_measurable_comp (hqm.mono (coordinateSigma_singleton o).le le_rfl)
  have h0 : 0 ≤ᵐ[ν] q := condExp_nonneg (ae_of_all _ fun c => by
    by_cases hc : c ∈ S <;> simp [hc])
  have h1 : q ≤ᵐ[ν] fun _ => (1 : ℝ) := by
    have h := condExp_mono (m := coordinateSigma {o}) hSi (integrable_const (1 : ℝ))
      (ae_of_all _ fun c => by by_cases hc : c ∈ S <;> simp [hc])
    rwa [condExp_const (coordinateSigma_le _)] at h
  let r : X → ℝ := fun x => max 0 (min 1 (b x))
  have hr : Measurable r := measurable_const.max (measurable_const.min hb)
  have hr01 : ∀ x, 0 ≤ r x ∧ r x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hqr : q =ᵐ[ν] fun c => r (c o) := by
    filter_upwards [h0, h1] with c hc0 hc1
    have e : q c = b (c o) := congrFun eb c
    change q c = max 0 (min 1 (b (c o)))
    rw [← e, min_eq_right hc1, max_eq_right (by simpa using hc0)]
  refine ⟨r, fun U hU => ⟨hr hU, hkey.mk q ⁻¹' U,
    hkey.stronglyMeasurable_mk.measurable hU, ?_⟩, hr01, hqr⟩
  exact (hqr.symm.trans hkey.ae_eq_mk).preimage U

omit [Countable Γ] [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] [∀ n, Fintype (E n)]
  hE hcover in
theorem setIntegral_comp_eq_integral_smul (d : ℕ) {S : Set ((Fin (d + 1) → Bool) → X)}
    (hS : MeasurableSet[coordinateSigma {fun _ => false}ᶜ] S) {r : X → ℝ} (hr : Measurable r)
    (hqr : (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))[S.indicator fun _ => 1 |
        coordinateSigma {fun _ => false}] =ᵐ[(cubeMeasure Γ μ (d + 1) :
          Measure ((Fin (d + 1) → Bool) → X))] fun c => r (c fun _ => false))
    {φ : X → ℂ} (hφ : Measurable φ) {C : ℝ} (hφC : ∀ x, ‖φ x‖ ≤ C) :
    ∫ c in S, φ (c fun _ => false) ∂(cubeMeasure Γ μ (d + 1) :
      Measure ((Fin (d + 1) → Bool) → X)) = ∫ x, r x • φ x ∂(μ : Measure X) := by
  set ν := (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X)) with hν
  set o : Fin (d + 1) → Bool := fun _ => false with ho
  have hSm : MeasurableSet S := coordinateSigma_le _ S hS
  have hp : Measurable fun c : (Fin (d + 1) → Bool) → X => c o := measurable_pi_apply o
  have hφp : Measurable[coordinateSigma {o}] fun c : (Fin (d + 1) → Bool) → X => φ (c o) :=
    hφ.comp (measurable_coordinateSigma_apply (Set.mem_singleton o))
  have hSi : Integrable (S.indicator fun _ => (1 : ℝ)) ν :=
    (integrable_const 1).indicator hSm
  have hφi : Integrable (fun c : (Fin (d + 1) → Bool) → X => φ (c o)) ν :=
    integrable_of_bound (hφ.comp hp) fun c => hφC _
  have hprod : Integrable ((S.indicator fun _ => (1 : ℝ)) • fun c => φ (c o)) ν := by
    refine (hφi.indicator hSm).congr (ae_of_all _ fun c => ?_)
    by_cases hc : c ∈ S <;> simp [hc]
  have hpull := condExp_smul_of_aestronglyMeasurable_right (m := coordinateSigma {o}) hSi hprod
    hφp.stronglyMeasurable.aestronglyMeasurable
  rw [← integral_indicator hSm]
  calc ∫ c, S.indicator (fun c => φ (c o)) c ∂ν
      = ∫ c, ((S.indicator fun _ => (1 : ℝ)) • fun c => φ (c o)) c ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun c => ?_)
        by_cases hc : c ∈ S <;> simp [hc]
    _ = ∫ c, (ν[(S.indicator fun _ => (1 : ℝ)) • fun c => φ (c o) | coordinateSigma {o}]) c ∂ν :=
        (integral_condExp (coordinateSigma_le _)).symm
    _ = ∫ c, r (c o) • φ (c o) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hqr] with c h1 h2
        rw [h1, Pi.smul_apply', h2]
    _ = ∫ x, r x • φ x ∂(μ : Measure X) := by
        have hm' : AEStronglyMeasurable (fun x => r x • φ x) (Measure.map (fun c => c o) ν) :=
          (hr.smul hφ).aestronglyMeasurable
        rw [← map_eval_cubeMeasure Γ μ (d + 1) o, integral_map hp.aemeasurable hm']

theorem setIntegral_comp_eq_zero_of_ghkPow_eq_zero (d : ℕ) {f : X → ℂ} (hf : Measurable f)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (h0 : Statements.ghkPow (Γ := Γ) (μ : Measure X) (d + 1) f = 0)
    (B : Set ((Fin (d + 1) → Bool) → X))
    (hB : MeasurableSet[coordinateSigma {fun _ => false}ᶜ] B) :
    ∫ c in B, f (c fun _ => false) ∂(cubeMeasure Γ μ (d + 1) :
      Measure ((Fin (d + 1) → Bool) → X)) = 0 := by
  classical
  have hp : Measurable fun c : (Fin (d + 1) → Bool) → X => c fun _ => false :=
    measurable_pi_apply _
  have hfp : Integrable (fun c : (Fin (d + 1) → Bool) → X => f (c fun _ => false))
      (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X)) :=
    integrable_of_bound (hf.comp hp) fun c => hf1 _
  have hbasic : ∀ R ∈ piiUnionInter (fun v => {s | MeasurableSet[MeasurableSpace.comap
      (fun c : (Fin (d + 1) → Bool) → X => c v) mX] s}) {fun _ => false}ᶜ,
      ∫ c in R, f (c fun _ => false) ∂(cubeMeasure Γ μ (d + 1) :
        Measure ((Fin (d + 1) → Bool) → X)) = 0 := by
    rintro _ ⟨t, ht, g, hg, rfl⟩
    have hot : (fun _ => false) ∉ t := fun h => ht (Finset.mem_coe.2 h) rfl
    simp only [Set.mem_ofPred_eq, MeasurableSpace.measurableSet_comap] at hg
    choose! U hU hgU using hg
    let G : (Fin (d + 1) → Bool) → X → ℂ := fun ω x =>
      (if ω = (fun _ => false) then f x else 1) *
        (if ω ∈ t then (U ω).indicator (fun _ => (1 : ℂ)) x else 1)
    have hGm : ∀ ω, Measurable (G ω) := fun ω => by
      refine Measurable.mul ?_ ?_
      · split_ifs
        · exact hf
        · exact measurable_const
      · split_ifs with h
        · exact measurable_const.indicator (hU ω h)
        · exact measurable_const
    have hG1 : ∀ ω x, ‖G ω x‖ ≤ 1 := fun ω x => by
      simp only [G, norm_mul]
      refine (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · split_ifs
        · exact hf1 x
        · simp
      · split_ifs
        · by_cases hx : x ∈ U ω <;> simp [hx]
        · simp
    have hGo : G (fun _ => false) = f := by
      funext x
      simp [G, hot]
    have hR : MeasurableSet (⋂ ω ∈ t, g ω) := Finset.measurableSet_biInter t fun ω hω => by
      rw [← hgU ω hω]
      exact measurable_pi_apply ω (hU ω hω)
    have hz := integral_prod_cubeMeasure_eq_zero μ E hE hcover d G hGm hG1 (by rw [hGo]; exact h0)
    rw [← integral_indicator hR]
    refine (integral_congr_ae (ae_of_all _ fun c => ?_)).trans hz
    by_cases hc : c ∈ ⋂ ω ∈ t, g ω
    · rw [Set.indicator_of_mem hc]
      have hcU : ∀ ω ∈ t, c ω ∈ U ω := fun ω hω => by
        have h := Set.mem_iInter₂.1 hc ω hω
        rw [← hgU ω hω] at h
        exact h
      rw [Finset.prod_eq_single (fun _ => false) (fun ω _ hω => ?_)
        (fun h => absurd (Finset.mem_univ _) h)]
      · simp [G, hot]
      · by_cases hωt : ω ∈ t
        · simp [G, hω, hωt, hcU ω hωt]
        · simp [G, hω, hωt]
    · rw [Set.indicator_of_notMem hc]
      obtain ⟨ω, hω, hcω⟩ : ∃ ω ∈ t, c ω ∉ U ω := by
        by_contra hne
        push Not at hne
        exact hc (Set.mem_iInter₂.2 fun ω hω => by rw [← hgU ω hω]; exact hne ω hω)
      have hωo : ω ≠ fun _ => false := fun h => hot (h ▸ hω)
      exact (Finset.prod_eq_zero (Finset.mem_univ ω) (by simp [G, hωo, hω, hcω])).symm
  have huniv : ∫ c, f (c fun _ => false) ∂(cubeMeasure Γ μ (d + 1) :
      Measure ((Fin (d + 1) → Bool) → X)) = 0 := by
    have h := hbasic Set.univ ⟨∅, by simp, fun _ => Set.univ, by simp, by simp⟩
    simpa using h
  refine MeasurableSpace.induction_on_inter (m := coordinateSigma {fun _ => false}ᶜ)
      (C := fun B _ => ∫ c in B, f (c fun _ => false) ∂(cubeMeasure Γ μ (d + 1) :
        Measure ((Fin (d + 1) → Bool) → X)) = 0)
      (generateFrom_piiUnionInter_measurableSet
        (fun v => MeasurableSpace.comap (fun c : (Fin (d + 1) → Bool) → X => c v) mX)
        {fun _ => false}ᶜ).symm
      (isPiSystem_piiUnionInter _ (fun v => @MeasurableSpace.isPiSystem_measurableSet _
        (MeasurableSpace.comap (fun c : (Fin (d + 1) → Bool) → X => c v) mX)) _)
    (by simp) hbasic ?_ ?_ B hB
  · intro B hBm ih
    rw [setIntegral_compl (coordinateSigma_le _ B hBm) hfp, ih, huniv, sub_zero]
  · intro F hd hFm ih
    rw [integral_iUnion (fun i => coordinateSigma_le _ _ (hFm i)) hd hfp.integrableOn]
    simp [ih]

theorem condExp_comp_eq_zero_of_ghkPow_eq_zero (d : ℕ) {f : X → ℂ} (hf : Measurable f)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (h0 : Statements.ghkPow (Γ := Γ) (μ : Measure X) (d + 1) f = 0) :
    (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))[fun c => f (c fun _ => false) |
      coordinateSigma {fun _ => false}ᶜ] =ᵐ[(cubeMeasure Γ μ (d + 1) :
        Measure ((Fin (d + 1) → Bool) → X))] 0 :=
  (ae_eq_condExp_of_forall_setIntegral_eq (coordinateSigma_le _)
    (integrable_of_bound (hf.comp (measurable_pi_apply _)) fun c => hf1 _)
    (fun _ _ _ => integrableOn_zero) (fun B hB _ => by
      simp only [Function.comp_apply]
      rw [setIntegral_comp_eq_zero_of_ghkPow_eq_zero μ E hE hcover d hf hf1 h0 B hB]
      simp) aestronglyMeasurable_zero).symm

theorem condExp_fourierSigma_eq_zero (d : ℕ) {f : X → ℂ} (hf : Measurable f)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (h0 : Statements.ghkPow (Γ := Γ) (μ : Measure X) (d + 1) f = 0) :
    (μ : Measure X)[f | fourierSigma Γ μ d] =ᵐ[(μ : Measure X)] 0 := by
  have hp : Measurable fun c : (Fin (d + 1) → Bool) → X => c fun _ => false :=
    measurable_pi_apply _
  have hfi : Integrable f (μ : Measure X) := integrable_of_bound hf hf1
  refine (ae_eq_condExp_of_forall_setIntegral_eq (fourierSigma_le Γ μ d) hfi
    (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_) aestronglyMeasurable_zero).symm
  obtain ⟨hAm, B, hB, hAB⟩ := hA
  simp only [integral_zero]
  rw [← map_eval_cubeMeasure Γ μ (d + 1) (fun _ => false),
    setIntegral_map hAm hf.aestronglyMeasurable hp.aemeasurable, setIntegral_congr_set hAB,
    setIntegral_comp_eq_zero_of_ghkPow_eq_zero μ E hE hcover d hf hf1 h0 B hB]

theorem ghkPow_eq_zero_of_condExp_fourierSigma (d : ℕ) {f : X → ℂ} (hf : Measurable f)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (h : (μ : Measure X)[f | fourierSigma Γ μ d] =ᵐ[(μ : Measure X)] 0) :
    Statements.ghkPow (Γ := Γ) (μ : Measure X) (d + 1) f = 0 := by
  classical
  set ν := (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X)) with hν
  have hp : Measurable fun c : (Fin (d + 1) → Bool) → X => c fun _ => false :=
    measurable_pi_apply _
  have hfi : Integrable f (μ : Measure X) := integrable_of_bound hf hf1
  have hfp : Integrable (fun c : (Fin (d + 1) → Bool) → X => f (c fun _ => false)) ν :=
    integrable_of_bound (hf.comp hp) fun c => hf1 _
  have hS : ∀ S, MeasurableSet[coordinateSigma {fun _ => false}ᶜ] S →
      ∫ c in S, f (c fun _ => false) ∂ν = 0 := by
    intro S hS
    obtain ⟨r, hrF, hr01, hqr⟩ := exists_measurable_fourierSigma_condExp μ E hE hcover d hS
    rw [setIntegral_comp_eq_integral_smul μ d hS
      (hrF.mono (fourierSigma_le Γ μ d) le_rfl) hqr hf hf1]
    have hrs : StronglyMeasurable[fourierSigma Γ μ d] r := hrF.stronglyMeasurable
    have hrf : Integrable (r • f) (μ : Measure X) :=
      integrable_of_bound ((hrF.mono (fourierSigma_le Γ μ d) le_rfl).smul hf) (C := 1)
        fun x => by
          rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr01 x).1]
          exact (mul_le_mul (hr01 x).2 (hf1 x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hpull := condExp_smul_of_aestronglyMeasurable_left (m := fourierSigma Γ μ d)
      hrs.aestronglyMeasurable hrf hfi
    rw [← integral_condExp (fourierSigma_le Γ μ d)]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hpull, h] with x h1 h2
    change (μ : Measure X)[r • f | fourierSigma Γ μ d] x = 0
    rw [h1, Pi.smul_apply', h2, Pi.zero_apply, smul_zero]
  have hc : ν[fun c => f (c fun _ => false) | coordinateSigma {fun _ => false}ᶜ] =ᵐ[ν] 0 :=
    (ae_eq_condExp_of_forall_setIntegral_eq (coordinateSigma_le _) hfp
      (fun _ _ _ => integrableOn_zero) (fun S' hS' _ => by rw [hS S' hS']; simp)
      aestronglyMeasurable_zero).symm
  set H : ((Fin (d + 1) → Bool) → X) → ℂ := fun c =>
    ∏ ω ∈ univ.erase (fun _ => false), (starRingEnd ℂ)^[#{i | ω i}] (f (c ω)) with hHdef
  have hHm : StronglyMeasurable[coordinateSigma {fun _ => false}ᶜ] H := by
    refine (Finset.measurable_prod _ fun ω hω => ?_).stronglyMeasurable
    exact (measurable_iterate_conj_comp hf _).comp (measurable_coordinateSigma_apply
      (Finset.ne_of_mem_erase hω))
  have hH1 : ∀ c, ‖H c‖ ≤ 1 := fun c => by
    rw [hHdef, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => by
      rw [iterate_conj_norm]
      exact hf1 _
  have hz := integral_mul_eq_zero_of_condExp_eq_zero (coordinateSigma_le _) hfp hHm hH1 hc
  rw [← re_integral_cubeMeasure_eq_ghkPow μ E hE hcover d hf hf1]
  have e : (fun c : (Fin (d + 1) → Bool) → X => ∏ ω : Fin (d + 1) → Bool,
      (starRingEnd ℂ)^[#{i | ω i}] (f (c ω))) = fun c => f (c fun _ => false) * H c := by
    funext c
    rw [hHdef, ← Finset.mul_prod_erase univ _ (Finset.mem_univ (fun _ => false))]
    simp
  rw [e, hz, Complex.zero_re]

theorem ghkPow_eq_zero_iff_condExp_fourierSigma (d : ℕ) {f : X → ℂ} (hf : Measurable f)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) :
    Statements.ghkPow (Γ := Γ) (μ : Measure X) (d + 1) f = 0 ↔
      (μ : Measure X)[f | fourierSigma Γ μ d] =ᵐ[(μ : Measure X)] 0 :=
  ⟨condExp_fourierSigma_eq_zero μ E hE hcover d hf hf1,
    ghkPow_eq_zero_of_condExp_fourierSigma μ E hE hcover d hf hf1⟩

end B0182
