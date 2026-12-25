module

public import B0114.Gaussian.Orthant
public import B0114.InnerProduct.Flags

@[expose] public section

namespace B0114

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

noncomputable def levelVector (n a : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k => (if k.val < a then 1 else 0) - (a : ℝ) / n

theorem inner_levelVector {n a : ℕ} (ha : a ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪levelVector n a, x⟫ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < a), (x k - (∑ i, x i) / n) := by
  rw [real_inner_eq_sum]
  simp only [levelVector, PiLp.toLp_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, ← Finset.sum_filter, Finset.sum_const, card_filter_val_lt ha, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

theorem sum_levelVector {n a : ℕ} (hn : n ≠ 0) (ha : a ≤ n) : ∑ k, levelVector n a k = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [levelVector, PiLp.toLp_apply, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, card_filter_val_lt ha]
  field_simp
  ring

theorem inner_levelVector_levelVector {n a b : ℕ} (hn : n ≠ 0) (hb : b ≤ n) (hab : a ≤ b) :
    ⟪levelVector n a, levelVector n b⟫ = a - a * b / n := by
  have hsum : (∑ i, levelVector n b i) / (n : ℝ) = 0 := by
    rw [sum_levelVector hn hb]
    simp
  rw [inner_levelVector (hab.trans hb)]
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin n => k.val < a),
      levelVector n b k - (∑ i, levelVector n b i) / n = 1 - (b : ℝ) / n := by
    intro k hk
    have hk' : k.val < b := lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hab
    rw [hsum, sub_zero]
    simp only [levelVector, PiLp.toLp_apply, ite_eq_left hk']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_val_lt (hab.trans hb),
    nsmul_eq_mul]
  ring

theorem norm_eq_one_of_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (h : ⟪x, x⟫ = 1) : ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg x) zero_le_one two_ne_zero).mp (by rw [h, one_pow])

theorem measurable_euclidean_apply {n : ℕ} (k : Fin n) :
    Measurable fun y : EuclideanSpace ℝ (Fin n) => y k :=
  (measurable_pi_apply k).comp (WithLp.measurable_ofLp 2 _)

theorem centeredSumProbability_innerProduct {h : ℕ} (hh : 1 ≤ h) :
    centeredSumProbability (h + 2) {1, h + 1} =
      1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi) := by
  have hn0 : h + 2 ≠ 0 := by omega
  have hnr : ((h + 2 : ℕ) : ℝ) = h + 2 := by push_cast; ring
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨χ1, hχ1⟩ : ∃ χ, χ = levelVector (h + 2) 1 := ⟨_, rfl⟩
  obtain ⟨χ2, hχ2⟩ : ∃ χ, χ = levelVector (h + 2) (h + 1) := ⟨_, rfl⟩
  have h11 : ⟪χ1, χ1⟫ = (h + 1) / (h + 2) := by
    rw [hχ1, inner_levelVector_levelVector hn0 (by omega) le_rfl, hnr]
    field_simp
    push_cast
    ring
  have h22 : ⟪χ2, χ2⟫ = (h + 1) / (h + 2) := by
    rw [hχ2, inner_levelVector_levelVector hn0 (by omega) le_rfl, hnr]
    field_simp
    push_cast
    ring
  have h12 : ⟪χ1, χ2⟫ = 1 / (h + 2) := by
    rw [hχ1, hχ2, inner_levelVector_levelVector hn0 (by omega) (by omega), hnr]
    field_simp
    push_cast
    ring
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (h + 1) / (h + 2) := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hq]; positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt q := ⟨_, rfl⟩
  have hσpos : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.mpr hqpos
  have hσσ : σ⁻¹ * σ⁻¹ * q = 1 := by
    rw [← mul_inv, hσ, Real.mul_self_sqrt hqpos.le, inv_mul_cancel₀ hqpos.ne']
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (h + 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c < 1 := by
    rw [hc, div_lt_one (by positivity)]
    linarith
  obtain ⟨u, hu⟩ : ∃ u, u = σ⁻¹ • χ1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = σ⁻¹ • χ2 := ⟨_, rfl⟩
  have huu : ⟪u, u⟫ = 1 := by
    rw [hu, real_inner_smul_left, real_inner_smul_right, h11, ← mul_assoc, ← hq, hσσ]
  have hvv : ⟪v, v⟫ = 1 := by
    rw [hv, real_inner_smul_left, real_inner_smul_right, h22, ← mul_assoc, ← hq, hσσ]
  have huv : ⟪u, v⟫ = c := by
    rw [hu, hv, real_inner_smul_left, real_inner_smul_right, h12, ← mul_assoc, ← mul_inv, hσ,
      Real.mul_self_sqrt hqpos.le, hq, hc]
    field_simp
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (1 - c ^ 2) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨w, hw⟩ : ∃ w, w = s⁻¹ • (v - c • u) := ⟨_, rfl⟩
  have hvw : v = c • u + s • w := by
    rw [hw, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
    abel
  have huw : ⟪u, w⟫ = 0 := by
    rw [hw, real_inner_smul_right, inner_sub_right, real_inner_smul_right, huv, huu]
    ring
  have hww : ⟪w, w⟫ = 1 := by
    rw [hw, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, huu, hvv, huv, real_inner_comm u v, huv, ← mul_assoc, ← mul_inv,
      hs, Real.mul_self_sqrt (by nlinarith)]
    have hc2 : (1 : ℝ) - c ^ 2 ≠ 0 := (by nlinarith : (0 : ℝ) < 1 - c ^ 2).ne'
    first
      | (field_simp; ring)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = Real.arccos c := ⟨_, rfl⟩
  have hcosα : Real.cos α = c := by rw [hα]; exact Real.cos_arccos (by linarith) hc1.le
  have hsinα : Real.sin α = s := by rw [hα, Real.sin_arccos, hs]
  have hα0 : 0 < α := by rw [hα]; exact Real.arccos_pos.mpr hc1
  have hαπ : α < Real.pi := by rw [hα]; exact Real.arccos_lt_pi.mpr (by linarith)
  have hS : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) |
      0 < y 0 ∧ 0 < Real.cos α * y 0 + Real.sin α * y 1} :=
    (measurableSet_lt measurable_const (measurable_euclidean_apply 0)).inter
      (measurableSet_lt measurable_const
        (((measurable_euclidean_apply 0).const_mul _).add
          ((measurable_euclidean_apply 1).const_mul _)))
  have hpre : {x : EuclideanSpace ℝ (Fin (h + 2)) | ∀ a ∈ ({1, h + 1} : Finset ℕ),
      0 < ∑ l ∈ Finset.univ.filter (fun l : Fin (h + 2) => l.val < a),
        (x l - (∑ i, x i) / ((h + 2 : ℕ) : ℝ))} = planeProjection u w ⁻¹'
      {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ 0 < Real.cos α * y 0 + Real.sin α * y 1} := by
    ext x
    simp only [mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, mem_preimage, planeProjection_apply_zero, planeProjection_apply_one, hcosα,
      hsinα]
    rw [← inner_levelVector (n := h + 2) (a := 1) (by omega) x,
      ← inner_levelVector (n := h + 2) (a := h + 1) (by omega) x, ← hχ1, ← hχ2]
    have hux : ⟪u, x⟫ = σ⁻¹ * ⟪χ1, x⟫ := by rw [hu, real_inner_smul_left]
    have hvx : ⟪v, x⟫ = σ⁻¹ * ⟪χ2, x⟫ := by rw [hv, real_inner_smul_left]
    have hvx' : ⟪v, x⟫ = c * ⟪u, x⟫ + s * ⟪w, x⟫ := by
      rw [hvw, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hinv : 0 < σ⁻¹ := inv_pos.mpr hσpos
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [hux]; exact mul_pos hinv h1, ?_⟩
      rw [← hvx', hvx]
      exact mul_pos hinv h2
    · rintro ⟨h1, h2⟩
      rw [hux] at h1
      rw [← hvx', hvx] at h2
      exact ⟨pos_of_mul_pos_right h1 hinv.le, pos_of_mul_pos_right h2 hinv.le⟩
  have hmeasure : stdGaussian (EuclideanSpace ℝ (Fin (h + 2))) (planeProjection u w ⁻¹'
      {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ 0 < Real.cos α * y 0 + Real.sin α * y 1}) =
      ENNReal.ofReal ((Real.pi - α) / (2 * Real.pi)) := by
    rw [← Measure.map_apply (planeProjection u w).continuous.measurable hS,
      map_planeProjection_stdGaussian u w (norm_eq_one_of_inner_self huu)
        (norm_eq_one_of_inner_self hww) huw, stdGaussian_sector hα0 hαπ]
  rw [centeredSumProbability, hpre, Measure.real, hmeasure,
    ENNReal.toReal_ofReal (div_nonneg (by linarith) (by positivity)), hα,
    Real.arccos_eq_pi_div_two_sub_arcsin, hc]
  field_simp
  ring

theorem fractionalHaemers_compl_le_inv (F : Type*) [Field F] [CharP F 2] {h : ℕ}
    (hh : 1 ≤ h) :
    fractionalHaemers (conflictGraph (innerProductSign h))ᶜ F ≤
      (centeredSumProbability (h + 2) {1, h + 1})⁻¹ := by
  set β := centeredSumProbability (h + 2) {1, h + 1} with hβdef
  have hβpos : 0 < β := by
    rw [hβdef, centeredSumProbability_innerProduct hh]
    have : 0 ≤ Real.arcsin (1 / (h + 1)) := Real.arcsin_nonneg.mpr (by positivity)
    positivity
  have hJ : ∀ a ∈ ({1, h + 1} : Finset ℕ), a ≤ h + 2 := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · omega
    · rw [Finset.mem_singleton.mp ha]
      omega
  have hbound : ∀ ε : ℝ, 0 < ε → ε < β →
      fractionalHaemers (conflictGraph (innerProductSign h))ᶜ F ≤ (β - ε)⁻¹ := by
    intro ε hε hεβ
    obtain ⟨l, hl⟩ := (eventually_lt_card_thresholdWords (n := h + 2) (by omega)
      {1, h + 1} hJ hε).exists
    have hpos : 0 < β - ε := by linarith
    have hratio : (0 : ℝ) < ((thresholdWords (h + 2) l {1, h + 1}).card : ℝ) /
        ((h + 2 : ℕ) : ℝ) ^ l := hpos.trans hl
    have hcard : 0 < (thresholdWords (h + 2) l {1, h + 1}).card := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [h0, Nat.cast_zero, zero_div] at hratio
      exact lt_irrefl 0 hratio
    calc fractionalHaemers (conflictGraph (innerProductSign h))ᶜ F ≤
          ((h + 2 : ℕ) : ℝ) ^ l / (thresholdWords (h + 2) l {1, h + 1}).card :=
          fractionalHaemers_compl_le hh l hcard
      _ = (((thresholdWords (h + 2) l {1, h + 1}).card : ℝ) / ((h + 2 : ℕ) : ℝ) ^ l)⁻¹ :=
          (inv_div _ _).symm
      _ ≤ (β - ε)⁻¹ := inv_anti₀ hpos hl.le
  have hlim : Tendsto (fun ε : ℝ => (β - ε)⁻¹) (𝓝[>] 0) (𝓝 β⁻¹) := by
    have := ((tendsto_const_nhds (x := β)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))).inv₀
      (by simpa using hβpos.ne')
    simpa using this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds hβpos).filter_mono nhdsWithin_le_nhds] with ε h0 h1
  exact hbound ε h0 h1

theorem card_signVertex_innerProductSign (h : ℕ) :
    (Fintype.card (SignVertex (innerProductSign h)) : ℝ) = 2 ^ (2 * h + 1) := by
  rw [card_signVertex, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  ring

theorem innerProductCapacityBound :
    ∀ h : ℕ, 1 ≤ h → ∀ (F : Type) [Field F] [CharP F 2],
      shannonCapacity (conflictGraph (innerProductSign h))ᶜ ≤
          fractionalHaemers (conflictGraph (innerProductSign h))ᶜ F ∧
        fractionalHaemers (conflictGraph (innerProductSign h))ᶜ F ≤
          (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹ ∧
        2 ^ (2 * h + 1) * (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi)) ≤
          fractionalHaemers (conflictGraph (innerProductSign h)) F := by
  intro h hh F _ _
  have hβ := centeredSumProbability_innerProduct hh
  have hβpos : 0 < 1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi) := by
    have : 0 ≤ Real.arcsin (1 / (h + 1)) := Real.arcsin_nonneg.mpr (by positivity)
    positivity
  have hHc : fractionalHaemers (conflictGraph (innerProductSign h))ᶜ F ≤
      (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹ := by
    rw [← hβ]
    exact fractionalHaemers_compl_le_inv F hh
  refine ⟨shannonCapacity_le_fractionalHaemers _, hHc, ?_⟩
  have hdual := fractionalHaemers_duality (conflictGraph (innerProductSign h)) (F := F)
  rw [card_signVertex_innerProductSign] at hdual
  have hG0 := fractionalHaemers_nonneg (conflictGraph (innerProductSign h)) (F := F)
  have h1 : (2 : ℝ) ^ (2 * h + 1) ≤ fractionalHaemers (conflictGraph (innerProductSign h)) F *
      (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹ :=
    hdual.trans (mul_le_mul_of_nonneg_left hHc hG0)
  calc (2 : ℝ) ^ (2 * h + 1) * (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi)) ≤
        fractionalHaemers (conflictGraph (innerProductSign h)) F *
          (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹ *
            (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_right h1 hβpos.le
    _ = fractionalHaemers (conflictGraph (innerProductSign h)) F := by
        rw [mul_assoc, inv_mul_cancel₀ hβpos.ne', mul_one]

end B0114
