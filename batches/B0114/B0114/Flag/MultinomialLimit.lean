module

public import B0114.Chain.Coordinate
public import B0114.Flag.WordCount
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.CentralLimitTheorem

@[expose] public section

namespace B0114

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal RealInnerProductSpace

noncomputable def uniformMeasure (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  ((Fintype.card α : ℝ≥0∞))⁻¹ • Measure.count

section Uniform

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem uniformMeasure_apply_finset (s : Finset α) :
    uniformMeasure α s = ((Fintype.card α : ℝ≥0∞))⁻¹ * s.card := by
  rw [uniformMeasure, smul_apply, Measure.count_apply_finset, smul_eq_mul]

theorem isProbabilityMeasure_uniformMeasure [Nonempty α] :
    IsProbabilityMeasure (uniformMeasure α) := by
  constructor
  rw [← Finset.coe_univ, uniformMeasure_apply_finset, Finset.card_univ]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem integral_uniformMeasure [Nonempty α] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : α → E) :
    ∫ x, f x ∂uniformMeasure α = (Fintype.card α : ℝ)⁻¹ • ∑ x, f x := by
  have := isProbabilityMeasure_uniformMeasure (α := α)
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [Measure.real, uniformMeasure, smul_apply, Measure.count_singleton, smul_eq_mul,
    mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end Uniform

theorem real_inner_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = ∑ k, x k * y k := by
  simp [PiLp.inner_apply, mul_comm]

theorem tendsto_mean_exp_pow {n : ℕ} (hn : n ≠ 0) (u : Fin n → ℝ) (hu : ∑ j, u j = 0) :
    Tendsto (fun l : ℕ => ((n : ℂ)⁻¹ * ∑ j, exp ((((Real.sqrt l)⁻¹ * u j : ℝ) : ℂ) * I)) ^ l)
      atTop (𝓝 (exp (-((((n : ℝ)⁻¹ * ∑ j, u j ^ 2 : ℝ)) : ℂ) / 2))) := by
  set v : ℝ := (n : ℝ)⁻¹ * ∑ j, u j ^ 2 with hv
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hv0 : 0 ≤ v := by positivity
  rcases hv0.eq_or_lt with hv0 | hvpos
  · have hsum : ∑ j, u j ^ 2 = 0 :=
      (mul_eq_zero.mp hv0.symm).resolve_left (inv_ne_zero hn')
    have hu0 : ∀ j, u j = 0 := fun j =>
      (pow_eq_zero_iff two_ne_zero).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u j)).mp hsum j
          (Finset.mem_univ j))
    have hconst : ∀ l : ℕ,
        ((n : ℂ)⁻¹ * ∑ j, exp ((((Real.sqrt l)⁻¹ * u j : ℝ) : ℂ) * I)) ^ l = 1 := by
      intro l
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp [hu0, hnc]
    simp only [hconst, ← hv0, Complex.ofReal_zero, neg_zero, zero_div, Complex.exp_zero]
    exact tendsto_const_nhds
  · set σ := Real.sqrt v with hσdef
    have hσ : 0 < σ := Real.sqrt_pos.mpr hvpos
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have := isProbabilityMeasure_uniformMeasure (α := Fin n)
    let X : Fin n → ℝ := fun j => u j / σ
    have hX : AEMeasurable X (uniformMeasure (Fin n)) := (measurable_of_finite X).aemeasurable
    have h0 : (uniformMeasure (Fin n))[X] = 0 := by
      rw [integral_uniformMeasure]
      simp [X, ← Finset.sum_div, hu]
    have h1 : (uniformMeasure (Fin n))[X ^ 2] = 1 := by
      rw [integral_uniformMeasure]
      simp only [Pi.pow_apply, X, div_pow, ← Finset.sum_div, smul_eq_mul, Fintype.card_fin]
      rw [hσdef, Real.sq_sqrt hvpos.le, ← mul_div_assoc, ← hv, div_self hvpos.ne']
    have key := tendsto_charFun_inv_sqrt_mul_pow hX h0 h1 σ
    have hchar : ∀ s : ℝ, charFun ((uniformMeasure (Fin n)).map X) s =
        (n : ℂ)⁻¹ * ∑ j, exp (((s * X j : ℝ) : ℂ) * I) := by
      intro s
      rw [charFun_apply_real, integral_map hX (Measurable.aestronglyMeasurable (by fun_prop)),
        integral_uniformMeasure, Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_natCast]
      simp only [Complex.ofReal_mul]
    have hlim : exp (-(σ : ℂ) ^ 2 / 2) = exp (-((v : ℝ) : ℂ) / 2) := by
      rw [← Complex.ofReal_pow, hσdef, Real.sq_sqrt hvpos.le]
    rw [← hlim]
    refine key.congr fun l => ?_
    rw [hchar]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (Real.sqrt l)⁻¹ * σ * X j = (Real.sqrt l)⁻¹ * u j := by
      simp only [X]
      rw [mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hσ.ne']
    rw [hj]

noncomputable def wordVector (n l : ℕ) (w : Fin l → Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k => (Real.sqrt l)⁻¹ * ∑ s, ((if w s = k then 1 else 0) - (n : ℝ)⁻¹)

noncomputable def wordLaw (n l : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (uniformMeasure (Fin l → Fin n)).map (wordVector n l)

theorem inner_wordVector (n l : ℕ) (w : Fin l → Fin n) (t : EuclideanSpace ℝ (Fin n)) :
    ⟪wordVector n l w, t⟫ = (Real.sqrt l)⁻¹ * ∑ s, (t (w s) - (∑ k, t k) / n) := by
  rw [real_inner_eq_sum]
  simp only [wordVector, PiLp.toLp_apply, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum]
  rw [div_eq_inv_mul]

theorem charFun_wordLaw {n : ℕ} (hn : n ≠ 0) (l : ℕ) (t : EuclideanSpace ℝ (Fin n)) :
    charFun (wordLaw n l) t = ((n : ℂ)⁻¹ * ∑ j,
      exp ((((Real.sqrt l)⁻¹ * (t j - (∑ k, t k) / n) : ℝ) : ℂ) * I)) ^ l := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hterm : ∀ w : Fin l → Fin n, exp (((⟪wordVector n l w, t⟫ : ℝ) : ℂ) * I) =
      ∏ s, exp ((((Real.sqrt l)⁻¹ * (t (w s) - (∑ k, t k) / n) : ℝ) : ℂ) * I) := by
    intro w
    rw [inner_wordVector, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  have hprod : ∑ w : Fin l → Fin n,
      ∏ s, exp ((((Real.sqrt l)⁻¹ * (t (w s) - (∑ k, t k) / n) : ℝ) : ℂ) * I) =
      (∑ j, exp ((((Real.sqrt l)⁻¹ * (t j - (∑ k, t k) / n) : ℝ) : ℂ) * I)) ^ l := by
    rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [wordLaw, charFun_apply, integral_map (measurable_of_finite _).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)), integral_uniformMeasure,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Complex.real_smul]
  simp_rw [hterm]
  rw [hprod, mul_pow]
  congr 1
  simp [inv_pow]

noncomputable def centering (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun k => (Real.sqrt n)⁻¹ * (x k - (∑ i, x i) / n)
      map_add' := fun x y => by
        ext k
        simp only [PiLp.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x => by
        ext k
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum]
        ring }

theorem centering_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    centering n x k = (Real.sqrt n)⁻¹ * (x k - (∑ i, x i) / n) := rfl

theorem inner_centering (n : ℕ) (x t : EuclideanSpace ℝ (Fin n)) :
    ⟪centering n x, t⟫ = ⟪x, centering n t⟫ := by
  simp only [real_inner_eq_sum, centering_apply]
  have h1 : ∀ k, (Real.sqrt n)⁻¹ * (x k - (∑ i, x i) / n) * t k =
      (Real.sqrt n)⁻¹ * (x k * t k) - (Real.sqrt n)⁻¹ * ((∑ i, x i) / n) * t k := fun k => by
    ring
  have h2 : ∀ k, x k * ((Real.sqrt n)⁻¹ * (t k - (∑ i, t i) / n)) =
      (Real.sqrt n)⁻¹ * (x k * t k) - (Real.sqrt n)⁻¹ * ((∑ i, t i) / n) * x k := fun k => by
    ring
  simp only [h1, h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem norm_centering_sq (n : ℕ) (t : EuclideanSpace ℝ (Fin n)) :
    ‖centering n t‖ ^ 2 = (n : ℝ)⁻¹ * ∑ j, (t j - (∑ k, t k) / n) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [centering_apply, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    ← Finset.mul_sum]

theorem charFun_map_centering (n : ℕ) (t : EuclideanSpace ℝ (Fin n)) :
    charFun ((stdGaussian (EuclideanSpace ℝ (Fin n))).map (centering n)) t =
      exp (-(((n : ℝ)⁻¹ * ∑ j, (t j - (∑ k, t k) / n) ^ 2 : ℝ) : ℂ) / 2) := by
  rw [charFun_apply, integral_map (centering n).continuous.measurable.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [inner_centering]
  rw [← charFun_apply, charFun_stdGaussian, ← norm_centering_sq, Complex.ofReal_pow]

theorem card_filter_val_lt {n a : ℕ} (ha : a ≤ n) :
    (Finset.univ.filter fun k : Fin n => k.val < a).card = a := by
  have h : (Finset.univ.filter fun k : Fin n => k.val < a).map Fin.valEmbedding =
      Finset.range a := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hm
      exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [← Finset.card_map, h, Finset.card_range]

theorem sum_wordVector {n : ℕ} (hn : n ≠ 0) (l : ℕ) (w : Fin l → Fin n) :
    ∑ k, wordVector n l w k = 0 := by
  simp only [wordVector, PiLp.toLp_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [Finset.sum_sub_distrib, Finset.sum_ite_eq, hn]

theorem sum_filter_wordVector {n l : ℕ} (w : Fin l → Fin n) {a : ℕ} (ha : a ≤ n) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < a), wordVector n l w k =
      (Real.sqrt l)⁻¹ * ((lowerCount w a : ℝ) - l * a / n) := by
  unfold lowerCount
  simp only [wordVector, PiLp.toLp_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have hs : ∀ s, ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < a),
      ((if w s = k then (1 : ℝ) else 0) - (n : ℝ)⁻¹) =
        (if (w s).val < a then 1 else 0) - a * (n : ℝ)⁻¹ := by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_const, card_filter_val_lt ha,
      nsmul_eq_mul]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem wordVector_mem_iff {n l : ℕ} (hn : n ≠ 0) (hl : l ≠ 0) (J : Finset ℕ)
    (hJ : ∀ a ∈ J, a ≤ n) (w : Fin l → Fin n) :
    wordVector n l w ∈ chainSet n J (fun a => Finset.univ.filter fun k : Fin n => k.val < a) ↔
      w ∈ thresholdWords n l J := by
  simp only [chainSet, Set.mem_ofPred_eq, thresholdWords, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine forall₂_congr fun a ha => ?_
  rw [Finset.sum_sub_distrib, sum_filter_wordVector w (hJ a ha), sum_wordVector hn l w,
    zero_div, Finset.sum_const_zero, sub_zero]
  have hl' : (0 : ℝ) < Real.sqrt l :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hl)
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [mul_pos_iff_of_pos_left (inv_pos.mpr hl'), sub_pos, div_lt_iff₀ hn']
  constructor
  · intro h
    have h' : ((l * a : ℕ) : ℝ) < ((n * lowerCount w a : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h'
  · intro h
    have h' : ((l * a : ℕ) : ℝ) < ((n * lowerCount w a : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith

theorem eventually_lt_card_thresholdWords {n : ℕ} (hn : n ≠ 0) (J : Finset ℕ)
    (hJ : ∀ a ∈ J, a ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, centeredSumProbability n J - ε <
      ((thresholdWords n l J).card : ℝ) / (n : ℝ) ^ l := by
  set U : Set (EuclideanSpace ℝ (Fin n)) :=
    chainSet n J fun a => Finset.univ.filter fun k : Fin n => k.val < a with hUdef
  have hU : IsOpen U := isOpen_chainSet n J _
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hprob : ∀ l, IsProbabilityMeasure (wordLaw n l) := fun l => by
    have := isProbabilityMeasure_uniformMeasure (α := Fin l → Fin n)
    constructor
    rw [wordLaw, Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have hprob0 : IsProbabilityMeasure
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).map (centering n)) := by
    constructor
    rw [Measure.map_apply (centering n).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := fun l => ⟨wordLaw n l, hprob l⟩
  let μ0 : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
    ⟨(stdGaussian (EuclideanSpace ℝ (Fin n))).map (centering n), hprob0⟩
  have hconv : Tendsto μs atTop (𝓝 μ0) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
    simp only [μs, μ0, ProbabilityMeasure.coe_mk]
    simp_rw [charFun_wordLaw hn]
    rw [charFun_map_centering]
    exact tendsto_mean_exp_pow hn _ (sum_sub_mean_eq_zero hn t)
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hU
  have hpre : centering n ⁻¹' U = U := by
    ext x
    simp only [hUdef, chainSet, Set.mem_preimage, Set.mem_ofPred_eq]
    refine forall₂_congr fun a ha => ?_
    have hsum : ∑ i, centering n x i = 0 := by
      simp only [centering_apply]
      rw [← Finset.mul_sum, sum_sub_mean_eq_zero hn x, mul_zero]
    rw [hsum, zero_div]
    simp only [sub_zero, centering_apply]
    rw [← Finset.mul_sum]
    exact mul_pos_iff_of_pos_left
      (inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)))
  have hμ0U : (μ0 : Measure (EuclideanSpace ℝ (Fin n))) U =
      stdGaussian (EuclideanSpace ℝ (Fin n)) U := by
    simp only [μ0, ProbabilityMeasure.coe_mk]
    rw [Measure.map_apply (centering n).continuous.measurable hU.measurableSet, hpre]
  have hμsU : ∀ l, l ≠ 0 → (μs l : Measure (EuclideanSpace ℝ (Fin n))) U =
      ((n : ℝ≥0∞) ^ l)⁻¹ * (thresholdWords n l J).card := by
    intro l hl
    simp only [μs, ProbabilityMeasure.coe_mk]
    rw [wordLaw, Measure.map_apply (measurable_of_finite _) hU.measurableSet]
    have hset : wordVector n l ⁻¹' U = ↑(thresholdWords n l J) := by
      ext w
      simp only [Set.mem_preimage, Finset.mem_coe]
      exact wordVector_mem_iff hn hl J hJ w
    rw [hset, uniformMeasure_apply_finset, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_pow]
  have hβ : centeredSumProbability n J = (stdGaussian (EuclideanSpace ℝ (Fin n))).real U := rfl
  by_cases hneg : centeredSumProbability n J - ε < 0
  · refine Eventually.of_forall fun l => hneg.trans_le ?_
    positivity
  · push Not at hneg
    have hlt : ENNReal.ofReal (centeredSumProbability n J - ε) <
        (μ0 : Measure (EuclideanSpace ℝ (Fin n))) U := by
      rw [hμ0U, ENNReal.ofReal_lt_iff_lt_toReal hneg (measure_ne_top _ _)]
      change _ < (stdGaussian (EuclideanSpace ℝ (Fin n))).real U
      rw [← hβ]
      linarith
    have hev := eventually_lt_of_lt_liminf (hlt.trans_le hport)
    filter_upwards [hev, eventually_ne_atTop 0] with l hl hl0
    rw [hμsU l hl0] at hl
    have hfin : ((n : ℝ≥0∞) ^ l)⁻¹ * ((thresholdWords n l J).card : ℝ≥0∞) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by exact_mod_cast hn)))
        (ENNReal.natCast_ne_top _)
    rw [ENNReal.ofReal_lt_iff_lt_toReal hneg hfin] at hl
    convert hl using 1
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, div_eq_inv_mul]

end B0114
