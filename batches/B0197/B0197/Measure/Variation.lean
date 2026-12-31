module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

namespace B0197

open MeasureTheory Filter Topology Set
open scoped NNReal CompactlySupported ZeroAtInfty

noncomputable section

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]

theorem exists_bound_nnreal (f : C_c(X, ℝ≥0)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (f x : ℝ) ≤ C := by
  obtain ⟨C, hC⟩ := (NNReal.continuous_coe.comp (map_continuous f)).bounded_above_of_compact_support
    (f.hasCompactSupport.comp_left NNReal.coe_zero)
  exact ⟨max C 0, le_max_right _ _, fun x =>
    (Real.le_norm_self _).trans ((hC x).trans (le_max_left _ _))⟩

theorem norm_zeroAtInfty_le {G : C₀(X, E)} {C : ℝ} (hC : 0 ≤ C) (hG : ∀ x, ‖G x‖ ≤ C) :
    ‖G‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hC]
  exact hG

variable [NormedSpace ℝ E]

def variationValue (Λ : StrongDual ℝ C₀(X, E)) (f : C_c(X, ℝ≥0)) : ℝ :=
  sSup (Λ '' {G | ∀ x, ‖G x‖ ≤ (f x : ℝ)})

theorem bddAbove_variation (Λ : StrongDual ℝ C₀(X, E)) (f : C_c(X, ℝ≥0)) :
    BddAbove (Λ '' {G | ∀ x, ‖G x‖ ≤ (f x : ℝ)}) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_nnreal f
  refine ⟨‖Λ‖ * C, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  have h1 : ‖G‖ ≤ C := norm_zeroAtInfty_le hC0 fun x => (hG x).trans (hC x)
  calc Λ G ≤ ‖Λ G‖ := Real.le_norm_self _
    _ ≤ ‖Λ‖ * ‖G‖ := Λ.le_opNorm G
    _ ≤ ‖Λ‖ * C := mul_le_mul_of_nonneg_left h1 (norm_nonneg Λ)

theorem le_variationValue (Λ : StrongDual ℝ C₀(X, E)) {f : C_c(X, ℝ≥0)} {G : C₀(X, E)}
    (hG : ∀ x, ‖G x‖ ≤ (f x : ℝ)) : Λ G ≤ variationValue Λ f :=
  le_csSup (bddAbove_variation Λ f) ⟨G, hG, rfl⟩

theorem variationValue_le (Λ : StrongDual ℝ C₀(X, E)) {f : C_c(X, ℝ≥0)} {b : ℝ}
    (h : ∀ G : C₀(X, E), (∀ x, ‖G x‖ ≤ (f x : ℝ)) → Λ G ≤ b) : variationValue Λ f ≤ b :=
  csSup_le ⟨Λ 0, 0, fun x => by simp, rfl⟩ (by
    rintro _ ⟨G, hG, rfl⟩
    exact h G hG)

theorem variationValue_nonneg (Λ : StrongDual ℝ C₀(X, E)) (f : C_c(X, ℝ≥0)) :
    0 ≤ variationValue Λ f := by
  have := le_variationValue Λ (f := f) (G := 0) fun x => by simp
  rwa [map_zero] at this

theorem ratio_nonneg_le_one (f₁ f₂ : C_c(X, ℝ≥0)) (x : X) :
    0 ≤ (f₁ x : ℝ) / ((f₁ x : ℝ) + f₂ x) ∧ (f₁ x : ℝ) / ((f₁ x : ℝ) + f₂ x) ≤ 1 := by
  have h1 := (f₁ x).coe_nonneg
  have h2 := (f₂ x).coe_nonneg
  exact ⟨div_nonneg h1 (add_nonneg h1 h2), div_le_one_of_le₀ (by linarith) (add_nonneg h1 h2)⟩

def splitPart (f₁ f₂ : C_c(X, ℝ≥0)) (G : C₀(X, E)) (hG : ∀ x, ‖G x‖ ≤ (f₁ x : ℝ) + f₂ x) :
    C₀(X, E) where
  toFun x := ((f₁ x : ℝ) / ((f₁ x : ℝ) + f₂ x)) • G x
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    have hs : Continuous fun x => (f₁ x : ℝ) + f₂ x :=
      (NNReal.continuous_coe.comp (map_continuous f₁)).add
        (NNReal.continuous_coe.comp (map_continuous f₂))
    by_cases h0 : (f₁ x₀ : ℝ) + f₂ x₀ = 0
    · have hG0 : G x₀ = 0 := norm_le_zero_iff.1 ((hG x₀).trans h0.le)
      show Tendsto _ (𝓝 x₀) (𝓝 (((f₁ x₀ : ℝ) / ((f₁ x₀ : ℝ) + f₂ x₀)) • G x₀))
      rw [hG0, smul_zero]
      have hGt : Tendsto (fun x => ‖G x‖) (𝓝 x₀) (𝓝 0) := by
        have h := ((map_continuous G).norm.continuousAt (x := x₀)).tendsto
        rwa [hG0, norm_zero] at h
      refine squeeze_zero_norm (fun x => ?_) hGt
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ratio_nonneg_le_one f₁ f₂ x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (ratio_nonneg_le_one f₁ f₂ x).2
    · exact (((NNReal.continuous_coe.comp (map_continuous f₁)).continuousAt.div
        hs.continuousAt h0).smul (map_continuous G).continuousAt)
  zero_at_infty' := by
    have hGt := (ZeroAtInftyContinuousMapClass.zero_at_infty G).norm
    rw [norm_zero] at hGt
    refine squeeze_zero_norm (fun x => ?_) hGt
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ratio_nonneg_le_one f₁ f₂ x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (ratio_nonneg_le_one f₁ f₂ x).2

theorem splitPart_apply (f₁ f₂ : C_c(X, ℝ≥0)) (G : C₀(X, E))
    (hG : ∀ x, ‖G x‖ ≤ (f₁ x : ℝ) + f₂ x) (x : X) :
    splitPart f₁ f₂ G hG x = ((f₁ x : ℝ) / ((f₁ x : ℝ) + f₂ x)) • G x := rfl

theorem norm_splitPart_le (f₁ f₂ : C_c(X, ℝ≥0)) (G : C₀(X, E))
    (hG : ∀ x, ‖G x‖ ≤ (f₁ x : ℝ) + f₂ x) (x : X) : ‖splitPart f₁ f₂ G hG x‖ ≤ (f₁ x : ℝ) := by
  rw [splitPart_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ratio_nonneg_le_one f₁ f₂ x).1]
  have h1 := (f₁ x).coe_nonneg
  have h2 := (f₂ x).coe_nonneg
  rcases (add_nonneg h1 h2).eq_or_lt with h0 | h0
  · rw [← h0, div_zero, zero_mul]
    exact h1
  · calc (f₁ x : ℝ) / ((f₁ x : ℝ) + f₂ x) * ‖G x‖ ≤
        (f₁ x : ℝ) / ((f₁ x : ℝ) + f₂ x) * ((f₁ x : ℝ) + f₂ x) :=
          mul_le_mul_of_nonneg_left (hG x) (ratio_nonneg_le_one f₁ f₂ x).1
      _ = f₁ x := div_mul_cancel₀ _ h0.ne'

theorem norm_sub_splitPart_le (f₁ f₂ : C_c(X, ℝ≥0)) (G : C₀(X, E))
    (hG : ∀ x, ‖G x‖ ≤ (f₁ x : ℝ) + f₂ x) (x : X) :
    ‖G x - splitPart f₁ f₂ G hG x‖ ≤ (f₂ x : ℝ) := by
  rw [splitPart_apply]
  have h1 := (f₁ x).coe_nonneg
  have h2 := (f₂ x).coe_nonneg
  rcases (add_nonneg h1 h2).eq_or_lt with h0 | h0
  · have hG0 : G x = 0 := norm_le_zero_iff.1 ((hG x).trans h0.symm.le)
    rw [hG0, smul_zero, sub_zero, norm_zero]
    exact h2
  · have e : G x - ((f₁ x : ℝ) / ((f₁ x : ℝ) + f₂ x)) • G x =
        ((f₂ x : ℝ) / ((f₁ x : ℝ) + f₂ x)) • G x := by
      have hr : (f₂ x : ℝ) / ((f₁ x : ℝ) + f₂ x) = 1 - (f₁ x : ℝ) / ((f₁ x : ℝ) + f₂ x) := by
        rw [eq_sub_iff_add_eq, ← add_div, add_comm (f₂ x : ℝ), div_self h0.ne']
      rw [hr, sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h2 h0.le)]
    calc (f₂ x : ℝ) / ((f₁ x : ℝ) + f₂ x) * ‖G x‖ ≤
        (f₂ x : ℝ) / ((f₁ x : ℝ) + f₂ x) * ((f₁ x : ℝ) + f₂ x) :=
          mul_le_mul_of_nonneg_left (hG x) (div_nonneg h2 h0.le)
      _ = f₂ x := div_mul_cancel₀ _ h0.ne'

theorem variationValue_add (Λ : StrongDual ℝ C₀(X, E)) (f₁ f₂ : C_c(X, ℝ≥0)) :
    variationValue Λ (f₁ + f₂) = variationValue Λ f₁ + variationValue Λ f₂ := by
  refine le_antisymm (variationValue_le Λ fun G hG => ?_) ?_
  · have hG' : ∀ x, ‖G x‖ ≤ (f₁ x : ℝ) + f₂ x := fun x => by
      have := hG x
      rwa [CompactlySupportedContinuousMap.add_apply, NNReal.coe_add] at this
    have e : G = splitPart f₁ f₂ G hG' + (G - splitPart f₁ f₂ G hG') := by abel
    rw [e, map_add]
    exact add_le_add (le_variationValue Λ (norm_splitPart_le f₁ f₂ G hG'))
      (le_variationValue Λ (norm_sub_splitPart_le f₁ f₂ G hG'))
  · have key : ∀ G₂ : C₀(X, E), (∀ x, ‖G₂ x‖ ≤ (f₂ x : ℝ)) →
        variationValue Λ f₁ ≤ variationValue Λ (f₁ + f₂) - Λ G₂ := by
      intro G₂ hG₂
      refine variationValue_le Λ fun G₁ hG₁ => ?_
      have h := le_variationValue Λ (f := f₁ + f₂) (G := G₁ + G₂) fun x => by
        rw [add_apply,
          CompactlySupportedContinuousMap.add_apply, NNReal.coe_add]
        exact (norm_add_le _ _).trans (add_le_add (hG₁ x) (hG₂ x))
      rw [map_add] at h
      linarith
    have h2 : variationValue Λ f₂ ≤ variationValue Λ (f₁ + f₂) - variationValue Λ f₁ :=
      variationValue_le Λ fun G₂ hG₂ => by
        have := key G₂ hG₂
        linarith
    linarith

theorem variationValue_smul (Λ : StrongDual ℝ C₀(X, E)) (c : ℝ≥0) (f : C_c(X, ℝ≥0)) :
    variationValue Λ (c • f) = c * variationValue Λ f := by
  have happ : ∀ x, ((c • f) x : ℝ) = c * f x := fun x => by
    rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    rw [NNReal.coe_zero, zero_mul]
    refine le_antisymm (variationValue_le Λ fun G hG => ?_) (variationValue_nonneg Λ _)
    have hG0 : G = 0 := ZeroAtInftyContinuousMap.ext fun x => by
      have := hG x
      rw [happ, NNReal.coe_zero, zero_mul] at this
      exact norm_le_zero_iff.1 this
    rw [hG0, map_zero]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    refine le_antisymm (variationValue_le Λ fun G hG => ?_) ?_
    · have h := le_variationValue Λ (f := f) (G := (c : ℝ)⁻¹ • G) fun x => by
        rw [smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hc'), inv_mul_le_iff₀ hc', ← happ]
        exact hG x
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hc'] at h
      exact h
    · rw [← le_div_iff₀' hc']
      refine variationValue_le Λ fun G hG => ?_
      have h := le_variationValue Λ (f := c • f) (G := (c : ℝ) • G) fun x => by
        rw [smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos hc', happ]
        exact mul_le_mul_of_nonneg_left (hG x) hc'.le
      rw [map_smul, smul_eq_mul] at h
      rw [le_div_iff₀' hc']
      exact h

def variation (Λ : StrongDual ℝ C₀(X, E)) : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := (⟨variationValue Λ f, variationValue_nonneg Λ f⟩ : ℝ≥0)
  map_add' f₁ f₂ := NNReal.eq (variationValue_add Λ f₁ f₂)
  map_smul' c f := NNReal.eq (by
    change variationValue Λ (c • f) = (c : ℝ) * variationValue Λ f
    exact variationValue_smul Λ c f)

theorem coe_variation_apply (Λ : StrongDual ℝ C₀(X, E)) (f : C_c(X, ℝ≥0)) :
    (variation Λ f : ℝ) = variationValue Λ f := rfl

theorem variationValue_le_norm (Λ : StrongDual ℝ C₀(X, E)) {f : C_c(X, ℝ≥0)}
    (hf : ∀ x, f x ≤ 1) : variationValue Λ f ≤ ‖Λ‖ :=
  variationValue_le Λ fun G hG => by
    have h1 : ‖G‖ ≤ 1 := norm_zeroAtInfty_le zero_le_one fun x =>
      (hG x).trans (by exact_mod_cast hf x)
    calc Λ G ≤ ‖Λ G‖ := Real.le_norm_self _
      _ ≤ ‖Λ‖ * ‖G‖ := Λ.le_opNorm G
      _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg Λ)
      _ = ‖Λ‖ := mul_one _

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]

def variationMeasure (Λ : StrongDual ℝ C₀(X, E)) : Measure X :=
  NNRealRMK.rieszMeasure (variation Λ)

instance (Λ : StrongDual ℝ C₀(X, E)) : (variationMeasure Λ).Regular :=
  NNRealRMK.rieszMeasure_regular _

theorem integral_variationMeasure (Λ : StrongDual ℝ C₀(X, E)) (f : C_c(X, ℝ≥0)) :
    ∫ x, (f x : ℝ) ∂(variationMeasure Λ) = variationValue Λ f :=
  NNRealRMK.integral_rieszMeasure (variation Λ) f

theorem variationMeasure_univ_le (Λ : StrongDual ℝ C₀(X, E)) :
    variationMeasure Λ univ ≤ ENNReal.ofReal ‖Λ‖ := by
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
  obtain ⟨g, hg1, -, hgc, hg01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  set f : C_c(X, ℝ≥0) := CompactlySupportedContinuousMap.nnrealPart ⟨g, hgc⟩
  have hf : ∀ x, (f x : ℝ) = g x := fun x => by
    rw [CompactlySupportedContinuousMap.nnrealPart_apply]
    exact Real.coe_toNNReal _ (hg01 x).1
  have h1 : variationMeasure Λ K ≤ ∫⁻ x, f x ∂(variationMeasure Λ) := by
    rw [← lintegral_indicator_one hK.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.coe_one, ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe, NNReal.coe_one, hf, hg1 hx, Pi.one_apply]
    · rw [indicator_of_notMem hx]
      exact bot_le
  have h2 : ∫⁻ x, f x ∂(variationMeasure Λ) = ENNReal.ofReal (variationValue Λ f) := by
    rw [variationMeasure, NNRealRMK.lintegral_rieszMeasure, ← coe_variation_apply,
      ENNReal.ofReal_coe_nnreal]
  refine h1.trans (h2.trans_le (ENNReal.ofReal_le_ofReal (variationValue_le_norm Λ fun x => ?_)))
  rw [← NNReal.coe_le_coe, hf, NNReal.coe_one]
  exact (hg01 x).2

instance (Λ : StrongDual ℝ C₀(X, E)) : IsFiniteMeasure (variationMeasure Λ) :=
  ⟨(variationMeasure_univ_le Λ).trans_lt ENNReal.ofReal_lt_top⟩

theorem variationMeasure_real_univ_le (Λ : StrongDual ℝ C₀(X, E)) :
    (variationMeasure Λ).real univ ≤ ‖Λ‖ := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg Λ) (variationMeasure_univ_le Λ)

theorem abs_apply_le_integral_norm (Λ : StrongDual ℝ C₀(X, E)) {G : C₀(X, E)}
    (hG : HasCompactSupport G) : |Λ G| ≤ ∫ x, ‖G x‖ ∂(variationMeasure Λ) := by
  set f : C_c(X, ℝ≥0) := CompactlySupportedContinuousMap.nnrealPart
    ⟨⟨fun x => ‖G x‖, (map_continuous G).norm⟩, hG.norm⟩
  have hf : ∀ x, (f x : ℝ) = ‖G x‖ := fun x => by
    rw [CompactlySupportedContinuousMap.nnrealPart_apply]
    exact Real.coe_toNNReal _ (norm_nonneg (G x))
  have hint : ∫ x, ‖G x‖ ∂(variationMeasure Λ) = variationValue Λ f := by
    rw [← integral_variationMeasure]
    exact integral_congr_ae (Eventually.of_forall fun x => (hf x).symm)
  rw [hint, abs_le]
  constructor
  · have h := le_variationValue Λ (f := f) (G := -G) fun x => by
      rw [show (-G) x = -G x from rfl, norm_neg, hf]
    rw [map_neg] at h
    linarith
  · exact le_variationValue Λ fun x => (hf x).ge

end

end B0197
