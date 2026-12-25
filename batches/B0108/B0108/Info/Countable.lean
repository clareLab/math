module

public import B0039.Info.Entropy
public import B0108.Statements.Main
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open MeasureTheory Real

namespace B0108

open B0039

noncomputable section

variable {Ω Λ : Type*} [MeasurableSpace Ω] [Countable Λ] [MeasurableSpace Λ]
  [DiscreteMeasurableSpace Λ] {μ : Measure Ω}

theorem lintegral_comp_countable {U : Ω → Λ} (hU : Measurable U) (F : Λ → ENNReal) :
    ∫⁻ x, F (U x) ∂μ = ∑' u, F u * μ (U ⁻¹' {u}) := by
  rw [← lintegral_map Measurable.of_discrete hU, lintegral_countable']
  exact tsum_congr fun u => by rw [Measure.map_apply hU MeasurableSet.of_discrete]

theorem tsum_measure_preimage_eq_one [IsProbabilityMeasure μ] {U : Ω → Λ} (hU : Measurable U) :
    ∑' u, μ (U ⁻¹' {u}) = 1 := by
  have h := lintegral_comp_countable (μ := μ) hU (fun _ => 1)
  simpa using h.symm

omit [Countable Λ] [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ] in
theorem law_le_one [IsProbabilityMeasure μ] (U : Ω → Λ) (u : Λ) :
    (μ (U ⁻¹' {u})).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem summable_law [IsProbabilityMeasure μ] {U : Ω → Λ} (hU : Measurable U) :
    Summable fun u => (μ (U ⁻¹' {u})).toReal :=
  ENNReal.summable_toReal (by rw [tsum_measure_preimage_eq_one hU]; exact ENNReal.one_ne_top)

theorem tsum_law [IsProbabilityMeasure μ] {U : Ω → Λ} (hU : Measurable U) :
    ∑' u, (μ (U ⁻¹' {u})).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun u => measure_ne_top μ _), tsum_measure_preimage_eq_one hU,
    ENNReal.toReal_one]

theorem lawEntropy_le_of_kraft [IsProbabilityMeasure μ] {U : Ω → Λ} (hU : Measurable U)
    (L : Λ → ℝ) (hL : ∀ u, 0 ≤ L u) (hs : Summable fun u => (2 : ℝ) ^ (-L u))
    (hK : ∑' u, (2 : ℝ) ^ (-L u) ≤ 1) :
    lawEntropy μ U ≤ ∫⁻ x, ENNReal.ofReal (L (U x)) ∂μ := by
  set p : Λ → ℝ := fun u => (μ (U ⁻¹' {u})).toReal with hpdef
  have hp0 : ∀ u, 0 ≤ p u := fun u => ENNReal.toReal_nonneg
  have hR : ∫⁻ x, ENNReal.ofReal (L (U x)) ∂μ = ∑' u, ENNReal.ofReal (p u * L u) := by
    rw [lintegral_comp_countable hU (fun u => ENNReal.ofReal (L u))]
    refine tsum_congr fun u => ?_
    rw [ENNReal.ofReal_mul (hp0 u), hpdef, ENNReal.ofReal_toReal (measure_ne_top μ _), mul_comm]
  rw [hR]
  by_cases htop : ∑' u, ENNReal.ofReal (p u * L u) = ⊤
  · rw [htop]
    exact le_top
  have hsL : Summable fun u => p u * L u := by
    have h := ENNReal.summable_toReal htop
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (hp0 _) (hL _))] using h
  have hsp : Summable p := summable_law hU
  have hb : ∀ u, negMulLog (p u) / log 2 ≤ p u * L u + ((2 : ℝ) ^ (-L u) - p u) / log 2 := by
    intro u
    have h := negMulLog_le_of_pos (hp0 u) (Real.rpow_pos_of_pos two_pos (-L u))
    rw [Real.log_rpow two_pos] at h
    rw [div_le_iff₀ (Real.log_pos one_lt_two), add_mul,
      div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
    linarith
  have ha0 : ∀ u, 0 ≤ negMulLog (p u) / log 2 := fun u =>
    div_nonneg (Real.negMulLog_nonneg (hp0 u) (law_le_one U u)) (Real.log_pos one_lt_two).le
  have hsb : Summable fun u => p u * L u + ((2 : ℝ) ^ (-L u) - p u) / log 2 :=
    hsL.add ((hs.sub hsp).div_const _)
  have hsa : Summable fun u => negMulLog (p u) / log 2 := Summable.of_nonneg_of_le ha0 hb hsb
  have hle : ∑' u, negMulLog (p u) / log 2 ≤ ∑' u, p u * L u := by
    have h1 := hsa.tsum_le_tsum hb hsb
    have e : ∑' u, (p u * L u + ((2 : ℝ) ^ (-L u) - p u) / log 2) =
        ∑' u, p u * L u + ((∑' u, (2 : ℝ) ^ (-L u)) - 1) / log 2 := by
      rw [hsL.tsum_add ((hs.sub hsp).div_const _), tsum_div_const, hs.tsum_sub hsp, tsum_law hU]
    have h2 : ((∑' u, (2 : ℝ) ^ (-L u)) - 1) / log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_pos one_lt_two).le
    linarith
  show ∑' u, ENNReal.ofReal (negMulLog (p u) / log 2) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hsa,
    ← ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg (hp0 u) (hL u)) hsL]
  exact ENNReal.ofReal_le_ofReal hle

theorem lawEntropy_le_of_gaussian [IsProbabilityMeasure μ] {U : Ω → Λ} (hU : Measurable U)
    (ℓ : Λ → ℝ) (hℓ : ∀ u, 0 ≤ ℓ u) {K : ℝ} (hK : 0 ≤ K)
    (hs : Summable fun u => (2 : ℝ) ^ (-K * ℓ u)) (hb : ∑' u, (2 : ℝ) ^ (-K * ℓ u) ≤ 2 ^ K) :
    lawEntropy μ U ≤
      ENNReal.ofReal K + ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (ℓ (U x)) ∂μ := by
  have e : ∀ u, (2 : ℝ) ^ (-(K * ℓ u + K)) = (2 : ℝ) ^ (-K * ℓ u) * (2 : ℝ) ^ (-K) := fun u => by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have hs' : Summable fun u => (2 : ℝ) ^ (-(K * ℓ u + K)) := by
    simp only [e]
    exact hs.mul_right _
  have hK' : ∑' u, (2 : ℝ) ^ (-(K * ℓ u + K)) ≤ 1 := by
    simp only [e]
    rw [tsum_mul_right]
    calc (∑' u, (2 : ℝ) ^ (-K * ℓ u)) * (2 : ℝ) ^ (-K) ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ (-K) :=
          mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos two_pos _).le
      _ = 1 := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have h := lawEntropy_le_of_kraft (μ := μ) hU (fun u => K * ℓ u + K)
    (fun u => by have := hℓ u; positivity) hs' hK'
  refine h.trans (le_of_eq ?_)
  have hm : Measurable fun x => ENNReal.ofReal (ℓ (U x)) :=
    ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp hU)
  have e2 : ∀ x, ENNReal.ofReal (K * ℓ (U x) + K) =
      ENNReal.ofReal K * ENNReal.ofReal (ℓ (U x)) + ENNReal.ofReal K := fun x => by
    rw [ENNReal.ofReal_add (by have := hℓ (U x); positivity) hK, ENNReal.ofReal_mul hK]
  simp_rw [e2]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hm, add_comm]

theorem logb_card_le_of_gaussian {Λ : Type*} [Group Λ] (ℓ : Λ → ℝ) {K c : ℝ} (hK : 0 ≤ K)
    (hs : Summable fun u => (2 : ℝ) ^ (-K * ℓ u)) (hb : ∑' u, (2 : ℝ) ^ (-K * ℓ u) ≤ 2 ^ K)
    (L : Subgroup Λ) (hL : (L : Set Λ).Finite) (hc : ∀ u ∈ L, ℓ u ≤ c) :
    Real.logb 2 (Nat.card L) ≤ K + K * c := by
  have hcard : Nat.card L = hL.toFinset.card := Nat.card_eq_card_finite_toFinset hL
  have hpos : 0 < hL.toFinset.card :=
    Finset.card_pos.2 ⟨1, hL.mem_toFinset.2 L.one_mem⟩
  have h1 : ∀ u ∈ hL.toFinset, (2 : ℝ) ^ (-K * c) ≤ (2 : ℝ) ^ (-K * ℓ u) := by
    intro u hu
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := hc u (hL.mem_toFinset.1 hu)
    nlinarith
  have h2 : (hL.toFinset.card : ℝ) * (2 : ℝ) ^ (-K * c) ≤ (2 : ℝ) ^ K := by
    have h3 := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    exact h3.trans ((hs.sum_le_tsum _ fun u _ => (Real.rpow_pos_of_pos two_pos _).le).trans hb)
  have h4 : (hL.toFinset.card : ℝ) ≤ (2 : ℝ) ^ (K + K * c) := by
    have h5 : (2 : ℝ) ^ (K + K * c) = (2 : ℝ) ^ K / (2 : ℝ) ^ (-K * c) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos two_pos _).ne', ← Real.rpow_add two_pos]
      congr 1
      ring
    rw [h5, le_div_iff₀ (Real.rpow_pos_of_pos two_pos _)]
    exact h2
  rw [hcard]
  calc Real.logb 2 (hL.toFinset.card : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (K + K * c)) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) h4
    _ = K + K * c := Real.logb_rpow two_pos (by norm_num)

theorem lintegral_neg_logb_le [IsProbabilityMeasure μ] {U : Ω → Λ} (hU : Measurable U)
    (lam : Λ → ℝ) (hlam : ∀ u, 0 < lam u) {c : ℝ} (hc : 0 < c)
    (hp : ∀ u, (μ (U ⁻¹' {u})).toReal ≤ c * lam u) :
    ∫⁻ x, ENNReal.ofReal (-Real.logb 2 (lam (U x))) ∂μ ≤
      ENNReal.ofReal (Real.logb 2 c) + lawEntropy μ U := by
  unfold lawEntropy
  rw [lintegral_comp_countable hU (fun u => ENNReal.ofReal (-Real.logb 2 (lam u)))]
  have key : ∀ u, ENNReal.ofReal (-Real.logb 2 (lam u)) * μ (U ⁻¹' {u}) ≤
      ENNReal.ofReal (Real.logb 2 c) * μ (U ⁻¹' {u}) +
        ENNReal.ofReal (negMulLog (μ (U ⁻¹' {u})).toReal / log 2) := by
    intro u
    have hq : μ (U ⁻¹' {u}) = ENNReal.ofReal (μ (U ⁻¹' {u})).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    have hq0 : 0 ≤ (μ (U ⁻¹' {u})).toReal := ENNReal.toReal_nonneg
    rw [hq, ENNReal.toReal_ofReal hq0, ← ENNReal.ofReal_mul' hq0, ← ENNReal.ofReal_mul' hq0]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le)
    rcases hq0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have hl : Real.logb 2 (μ (U ⁻¹' {u})).toReal ≤ Real.logb 2 c + Real.logb 2 (lam u) := by
        rw [← Real.logb_mul hc.ne' (hlam u).ne']
        exact Real.logb_le_logb_of_le (by norm_num) hpos (hp u)
      have he : negMulLog (μ (U ⁻¹' {u})).toReal / log 2 =
          -(μ (U ⁻¹' {u})).toReal * Real.logb 2 (μ (U ⁻¹' {u})).toReal := by
        rw [Real.negMulLog, Real.logb]
        ring
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_left hl hq0]
  refine (tsum_le_tsum key).trans (le_of_eq ?_)
  rw [tsum_add, ENNReal.tsum_mul_left, tsum_measure_preimage_eq_one hU, mul_one]

end

end B0108
