module

public import B0071.OneSite.SecondOrderBounds

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem antipodeCorrection_nonneg {k : ℕ} {m : ℝ} (hm : 0 ≤ m) (β : Fin (k + 1) → ℝ) (a z : ℝ) :
    0 ≤ antipodeCorrection m β a z :=
  integral_nonneg fun v ↦ le_min (le_max_right _ _) (antipodeGap_nonneg hm v)

theorem integrable_abs_pow_gaussianReal (j : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ j) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have := (memLp_id_gaussianReal' (μ := 0) (v := 1) j (by simp)).integrable_norm_pow hj.ne'
    simpa using this

theorem gaussianPi_real_pi_Ioo (N : ℕ) (a b : ℝ) :
    (gaussianPi N).real (univ.pi fun _ ↦ Ioo a b) = (gaussianReal 0 1).real (Ioo a b) ^ N := by
  rw [measureReal_def, gaussianPi, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, measureReal_def]

theorem gaussianPi_real_maxAbs_lt_le (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (gaussianPi N).real {U | maxAbs U < c} ≤ (2 * phi 0 * c) ^ N := by
  have hsub : {U : Fin N → ℝ | maxAbs U < c} ⊆ univ.pi fun _ ↦ Ioo (-c) c := fun U hU ↦
    mem_univ_pi.2 fun i ↦ abs_lt.1 ((abs_le_maxAbs U i).trans_lt hU)
  refine (measureReal_mono hsub).trans ?_
  rw [gaussianPi_real_pi_Ioo]
  refine pow_le_pow_left₀ measureReal_nonneg ?_ N
  have h := gaussianReal_real_Ioo_le (a := -c) (b := c) (by linarith)
  have e : phi 0 * (c - -c) = 2 * phi 0 * c := by ring
  linarith

theorem gainOverRest_lower_bound {m s a z u B P Q R X ζ K : ℝ} (hm : 0 < m) (hs : 0 < s)
    (hs1 : s ≤ 1 / 64) (hK : 0 ≤ K) (hs2 : 8 * (K + 2) * s ≤ m) (hz : 0 ≤ z)
    (hu : u ^ 2 = a ^ 2 + z ^ 2) (h1 : (a - m) ^ 2 + B + z ^ 2 = s ^ 2)
    (h2 : (u - m) ^ 2 + B ≤ s ^ 3) (hB : 0 ≤ B) (hP : -((B + Q) / 2) ≤ P)
    (hQ : Q ≤ (K + 1) * s ^ 2 / 16) (hR : R ≤ s / 4) (hX : -(2 * s) < X) (hζ : 4 * m < ζ) :
    m * s / 4 ≤ a * X + P + z * ζ - (a ^ 2 + B + z ^ 2) / 2 - (m * R - m ^ 2 / 2) := by
  have hKs1 := mul_nonneg hK hs.le
  have hsm : 16 * s ≤ m := by linarith
  have hss : s ^ 2 ≤ m * s / 16 := by
    have := mul_le_mul_of_nonneg_right hsm hs.le
    linarith
  have hs3 : s ^ 3 ≤ s ^ 2 / 64 := by
    have := mul_le_mul_of_nonneg_left hs1 (sq_nonneg s)
    linarith
  have hB2 : B ≤ s ^ 2 / 64 := by linarith [sq_nonneg (u - m)]
  have hum : (u - m) ^ 2 ≤ (s / 8) ^ 2 := by linarith
  obtain ⟨hum1, hum2⟩ := abs_le.1 (abs_le_of_sq_le_sq hum (by positivity))
  have e1 : 2 * m * (a - m) = u ^ 2 - m ^ 2 - s ^ 2 + B := by
    linear_combination (-1 : ℝ) * hu - h1
  have H2 := mul_nonneg hs.le (by linarith : (0 : ℝ) ≤ m + s / 8 - u)
  have hp1 : u ^ 2 - m ^ 2 ≤ s / 8 * (2 * m + s / 8) := by
    have H1 := mul_nonneg (by linarith : (0 : ℝ) ≤ s / 8 - (u - m))
      (by linarith : (0 : ℝ) ≤ u + m)
    linarith
  have hp2 : -(s / 8 * (2 * m + s / 8)) ≤ u ^ 2 - m ^ 2 := by
    have H1 := mul_nonneg (by linarith : (0 : ℝ) ≤ s / 8 + (u - m))
      (by linarith : (0 : ℝ) ≤ u + m)
    linarith
  have ha1 : m * (a - m) ≤ m * (s / 4) := by linarith [sq_nonneg s]
  have ha2 : m * (-(s / 4)) ≤ m * (a - m) := by linarith [sq_nonneg s]
  have ha3 : a - m ≤ s / 4 := le_of_mul_le_mul_left ha1 hm
  have ha4 : -(s / 4) ≤ a - m := le_of_mul_le_mul_left ha2 hm
  have hz2 : (3 * s / 4) ^ 2 ≤ z ^ 2 := by linarith [sq_le_sq' ha4 ha3]
  have hz3 : 3 * s / 4 ≤ z := (sq_le_sq₀ (by positivity) hz).1 hz2
  have hapos : 0 < a := by linarith
  have hx1 : a * (-(2 * s)) ≤ a * X := mul_le_mul_of_nonneg_left hX.le hapos.le
  have hzζ := mul_le_mul hz3 hζ.le (by positivity) hz
  have e2 : (a ^ 2 + B + z ^ 2) / 2 - m ^ 2 / 2 = s ^ 2 / 2 + m * (a - m) := by
    linear_combination h1 / 2
  have hKs0 := mul_le_mul_of_nonneg_right hs2 hs.le
  have hKs : (K + 1) * s ^ 2 ≤ m * s / 8 := by linarith [sq_nonneg s]
  linarith [mul_le_mul_of_nonneg_left ha3 hs.le, mul_le_mul_of_nonneg_left hR hm.le]

theorem antipodeCorrection_ge (k : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ c > 0, ∃ s₁ > 0, ∀ s, 0 < s → s ≤ s₁ → ∀ (β : Fin (k + 1) → ℝ) (a z : ℝ), 0 ≤ z →
      (a - m) ^ 2 + ∑ j, β j ^ 2 + z ^ 2 = s ^ 2 →
      (√(a ^ 2 + z ^ 2) - m) ^ 2 + ∑ j, β j ^ 2 ≤ s ^ 3 →
      c * s ^ (k + 3) ≤ antipodeCorrection m β a z := by
  have h1 := phi_pos 1
  have h5 := phi_pos (5 * m)
  refine ⟨m ^ 2 / 4 * phi 1 * (phi 1 / 2) ^ (k + 1) * phi (5 * m), by positivity,
    min (1 / 64) (m / (8 * (k + 2))), lt_min (by norm_num) (by positivity), ?_⟩
  intro s hs hs1 β a z hz hsq hN
  have hs64 : s ≤ 1 / 64 := hs1.trans (min_le_left _ _)
  have hsk : 8 * ((k : ℝ) + 2) * s ≤ m := by
    have := hs1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set E : Set ((Fin (k + 1) → ℝ) × (ℝ × ℝ)) :=
    (univ.pi fun _ ↦ Ioo (-(s / 4)) (s / 4)) ×ˢ (Ioo (-(2 * s)) (-s) ×ˢ Ioo (4 * m) (5 * m))
    with hEdef
  have hE : MeasurableSet E :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).prod
      (measurableSet_Ioo.prod measurableSet_Ioo)
  have hpt : ∀ v, E.indicator (fun _ ↦ m * s / 4) v ≤
      min (max (gainOverRest m β a z v) 0) (antipodeGap m v) := by
    intro v
    by_cases hv : v ∈ E
    · rw [indicator_of_mem hv]
      obtain ⟨hU, hX, hζ⟩ := hv
      have hU' : ∀ j, |v.1 j| < s / 4 := fun j ↦ abs_lt.2 (mem_univ_pi.1 hU j)
      have hR : maxAbs v.1 ≤ s / 4 := maxAbs_le (by positivity) fun j ↦ (hU' j).le
      refine le_min (le_max_of_le_left ?_) ?_
      · unfold gainOverRest movedVoronoiAffine
        refine gainOverRest_lower_bound (Q := ∑ j, v.1 j ^ 2) hm hs hs64 (Nat.cast_nonneg k) hsk hz
          (Real.sq_sqrt (by positivity)) hsq hN (sum_sq_nonneg _) ?_ ?_
          hR hX.1 hζ.1
        · rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (β j + v.1 j)]
        · have hle : ∑ j, v.1 j ^ 2 ≤ ∑ _j : Fin (k + 1), (s / 4) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ by
              have := abs_lt.1 (hU' j)
              nlinarith
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
          push_cast at hle
          linarith
      · have hR0 := maxAbs_nonneg v.1
        have hg := mul_le_mul_of_nonneg_left (le_max_left (-v.2.1 - maxAbs v.1) 0) hm.le
        have hX2 : 3 * s / 4 ≤ -v.2.1 - maxAbs v.1 := by linarith [hX.2]
        have := mul_le_mul_of_nonneg_left hX2 hm.le
        unfold antipodeGap
        nlinarith
    · rw [indicator_of_notMem hv]
      exact le_min (le_max_right _ _) (antipodeGap_nonneg hm.le v)
  have hint := integral_mono ((integrable_const (m * s / 4)).indicator hE)
    (integrable_min_gainOverRest hm.le β a z) hpt
  rw [integral_indicator_const _ hE, smul_eq_mul] at hint
  have hreal : (productGaussian (k + 1)).real E =
      (gaussianReal 0 1).real (Ioo (-(s / 4)) (s / 4)) ^ (k + 1) *
        ((gaussianReal 0 1).real (Ioo (-(2 * s)) (-s)) *
          (gaussianReal 0 1).real (Ioo (4 * m) (5 * m))) := by
    rw [hEdef, productGaussian, measureReal_prod_prod, measureReal_prod_prod,
      gaussianPi_real_pi_Ioo]
  have g1 : s / 2 * phi 1 ≤ (gaussianReal 0 1).real (Ioo (-(s / 4)) (s / 4)) := by
    have := gaussianReal_real_Ioo_ge (a := -(s / 4)) (b := s / 4) (c := 1) (by linarith)
      fun x hx ↦ by nlinarith [hx.1, hx.2]
    have e : s / 4 - -(s / 4) = s / 2 := by ring
    rwa [e] at this
  have g2 : s * phi 1 ≤ (gaussianReal 0 1).real (Ioo (-(2 * s)) (-s)) := by
    have := gaussianReal_real_Ioo_ge (a := -(2 * s)) (b := -s) (c := 1) (by linarith)
      fun x hx ↦ by nlinarith [hx.1, hx.2]
    have e : -s - -(2 * s) = s := by ring
    rwa [e] at this
  have g3 : m * phi (5 * m) ≤ (gaussianReal 0 1).real (Ioo (4 * m) (5 * m)) := by
    have := gaussianReal_real_Ioo_ge (a := 4 * m) (b := 5 * m) (c := 5 * m) (by linarith)
      fun x hx ↦ by nlinarith [hx.1, hx.2]
    have e : 5 * m - 4 * m = m := by ring
    rwa [e] at this
  have hprod : (s / 2 * phi 1) ^ (k + 1) * (s * phi 1 * (m * phi (5 * m))) ≤
      (productGaussian (k + 1)).real E := by
    rw [hreal]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) g1 (k + 1))
      (mul_le_mul g2 g3 (by positivity) measureReal_nonneg) (by positivity)
      (pow_nonneg measureReal_nonneg _)
  have e : m ^ 2 / 4 * phi 1 * (phi 1 / 2) ^ (k + 1) * phi (5 * m) * s ^ (k + 3) =
      (s / 2 * phi 1) ^ (k + 1) * (s * phi 1 * (m * phi (5 * m))) * (m * s / 4) := by ring
  rw [e]
  exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans hint

theorem antipodeCorrection_le_indicator {k : ℕ} {m a z : ℝ} (hm : 0 < m) (ha : m / 2 ≤ a)
    (haz : m ^ 2 ≤ a ^ 2 + z ^ 2) (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) :
    min (max (gainOverRest m 0 a z v) 0) (antipodeGap m v) ≤
      {w : (Fin (k + 1) → ℝ) × (ℝ × ℝ) |
        maxAbs w.1 < z * w.2.2 / m ∧ |w.2.1| < 2 * (z * w.2.2 / m)}.indicator
        (fun w ↦ 2 * z * w.2.2) v := by
  have e : gainOverRest m 0 a z v =
      a * v.2.1 + z * v.2.2 - (a ^ 2 + z ^ 2) / 2 - (m * maxAbs v.1 - m ^ 2 / 2) := by
    simp only [gainOverRest, movedVoronoiAffine, Pi.zero_apply, zero_mul, sq, mul_zero,
      Finset.sum_const_zero]
    ring
  have hR := maxAbs_nonneg v.1
  by_cases hpos : 0 < min (max (gainOverRest m 0 a z v) 0) (antipodeGap m v)
  · obtain ⟨hW, hD⟩ := lt_min_iff.1 hpos
    have hW' : 0 < gainOverRest m 0 a z v := by
      by_contra hc
      push Not at hc
      rw [max_eq_right hc] at hW
      exact lt_irrefl _ hW
    have hD' : 0 < -v.2.1 - maxAbs v.1 := by
      by_contra hc
      push Not at hc
      unfold antipodeGap at hD
      rw [max_eq_right hc, mul_zero] at hD
      exact lt_irrefl _ hD
    rw [e] at hW'
    have h1 : 0 ≤ a * (-v.2.1) := mul_nonneg (by linarith) (by linarith)
    have h2 : m / 2 * (-v.2.1) ≤ a * (-v.2.1) := mul_le_mul_of_nonneg_right ha (by linarith)
    have hzz : m * maxAbs v.1 + a * (-v.2.1) < z * v.2.2 := by nlinarith
    have hmem : v ∈ {w : (Fin (k + 1) → ℝ) × (ℝ × ℝ) |
        maxAbs w.1 < z * w.2.2 / m ∧ |w.2.1| < 2 * (z * w.2.2 / m)} := by
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hm]
        nlinarith
      · rw [abs_of_neg (by linarith), mul_div_assoc', lt_div_iff₀ hm]
        nlinarith
    rw [indicator_of_mem hmem]
    calc min (max (gainOverRest m 0 a z v) 0) (antipodeGap m v) ≤ antipodeGap m v :=
          min_le_right _ _
      _ = m * (-v.2.1 - maxAbs v.1) := by unfold antipodeGap; rw [max_eq_left hD'.le]
      _ ≤ 2 * z * v.2.2 := by nlinarith
  · push Not at hpos
    refine hpos.trans (indicator_nonneg (fun w hw ↦ ?_) v)
    have h0 : 0 < z * w.2.2 / m := (maxAbs_nonneg w.1).trans_lt hw.1
    have : 0 < z * w.2.2 := by
      have := mul_pos h0 hm
      rwa [div_mul_cancel₀ _ hm.ne'] at this
    linarith

theorem antipodeCorrection_le (k : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ C > 0, ∀ a z : ℝ, m / 2 ≤ a → 0 ≤ z → m ^ 2 ≤ a ^ 2 + z ^ 2 →
      antipodeCorrection (k := k) m 0 a z ≤ C * z ^ (k + 3) := by
  set I := ∫ t, |t| ^ (k + 3) ∂gaussianReal 0 1
  have hI : 0 ≤ I := integral_nonneg fun t ↦ pow_nonneg (abs_nonneg t) _
  have hφ := phi_pos 0
  set K₀ := 8 * phi 0 * (2 * phi 0) ^ (k + 1) * (1 / m) ^ (k + 2) * I
  have hK₀ : 0 ≤ K₀ := mul_nonneg (by positivity) hI
  refine ⟨K₀ + 1, by linarith, fun a z ha hz haz ↦ ?_⟩
  set S : Set ((Fin (k + 1) → ℝ) × (ℝ × ℝ)) :=
    {w | maxAbs w.1 < z * w.2.2 / m ∧ |w.2.1| < 2 * (z * w.2.2 / m)}
  set g : (Fin (k + 1) → ℝ) × (ℝ × ℝ) → ℝ := fun w ↦ 2 * z * w.2.2
  have hS : MeasurableSet S :=
    (measurableSet_lt (by fun_prop : Measurable fun w : (Fin (k + 1) → ℝ) × (ℝ × ℝ) ↦ maxAbs w.1)
      (by fun_prop : Measurable fun w : (Fin (k + 1) → ℝ) × (ℝ × ℝ) ↦ z * w.2.2 / m)).inter
      (measurableSet_lt (by fun_prop : Measurable fun w : (Fin (k + 1) → ℝ) × (ℝ × ℝ) ↦ |w.2.1|)
        (by fun_prop : Measurable fun w : (Fin (k + 1) → ℝ) × (ℝ × ℝ) ↦ 2 * (z * w.2.2 / m)))
  have hF : Integrable (S.indicator g) (productGaussian (k + 1)) := by
    refine integrable_productGaussian_of_abs_le ((by fun_prop : Measurable g).indicator hS)
      (2 * z) 1 fun v ↦ ?_
    rw [pow_one]
    refine (norm_indicator_le_norm_self (s := S) (f := g) (a := v)).trans ?_
    rw [Real.norm_eq_abs]
    simp only [g]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * z)]
    have h1 := mul_le_mul_of_nonneg_left (abs_le_one_add_sq v.2.2)
      (by positivity : (0 : ℝ) ≤ 2 * z)
    have hs : 0 ≤ ∑ i, v.1 i ^ 2 := sum_sq_nonneg _
    nlinarith [mul_nonneg hz hs, mul_nonneg hz (sq_nonneg v.2.1)]
  have hK := integral_mono (integrable_min_gainOverRest hm.le 0 a z) hF
    (antipodeCorrection_le_indicator hm ha haz)
  set c₁ := 2 * z * (2 * phi 0 * (z / m)) ^ (k + 1)
  have hc₁ : 0 ≤ c₁ := by positivity
  set T : Set (ℝ × ℝ) := {w | |w.1| < 2 * (z * w.2 / m)}
  have hT : MeasurableSet T :=
    measurableSet_lt (by fun_prop : Measurable fun w : ℝ × ℝ ↦ |w.1|)
      (by fun_prop : Measurable fun w : ℝ × ℝ ↦ 2 * (z * w.2 / m))
  set G : ℝ × ℝ → ℝ := T.indicator fun w ↦ c₁ * w.2 ^ (k + 2)
  have hG : Integrable G ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hB : Integrable (fun w : ℝ × ℝ ↦ c₁ * |w.2| ^ (k + 2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      ((integrable_abs_pow_gaussianReal (k + 2)).const_mul c₁).comp_snd _
    refine hB.mono' ((by fun_prop : Measurable fun w : ℝ × ℝ ↦ c₁ * w.2 ^ (k + 2)).indicator
      hT).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    refine (norm_indicator_le_norm_self (s := T) (fun w : ℝ × ℝ ↦ c₁ * w.2 ^ (k + 2)) w).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc₁, abs_pow]
  have hinner : ∀ w : ℝ × ℝ, ∫ U, S.indicator g (U, w) ∂gaussianPi (k + 1) ≤ G w := by
    intro w
    by_cases hX : |w.1| < 2 * (z * w.2 / m)
    · have hc : 0 < z * w.2 / m := by linarith [abs_nonneg w.1]
      have hzw : 0 < z * w.2 := by
        have := mul_pos hc hm
        rwa [div_mul_cancel₀ _ hm.ne'] at this
      have e : (fun U ↦ S.indicator g (U, w)) =
          {U : Fin (k + 1) → ℝ | maxAbs U < z * w.2 / m}.indicator (fun _ ↦ 2 * z * w.2) := by
        funext U
        by_cases hU : maxAbs U < z * w.2 / m
        · rw [indicator_of_mem (show (U, w) ∈ S from ⟨hU, hX⟩),
            indicator_of_mem (show U ∈ {U : Fin (k + 1) → ℝ | maxAbs U < z * w.2 / m} from hU)]
        · rw [indicator_of_notMem (show (U, w) ∉ S from fun h ↦ hU h.1),
            indicator_of_notMem
              (show U ∉ {U : Fin (k + 1) → ℝ | maxAbs U < z * w.2 / m} from hU)]
      rw [e, integral_indicator_const _ (measurableSet_lt (measurable_maxAbs _) measurable_const),
        smul_eq_mul]
      simp only [G]
      rw [indicator_of_mem (show w ∈ T from hX)]
      have hb := gaussianPi_real_maxAbs_lt_le (k + 1) hc.le
      have e2 : c₁ * w.2 ^ (k + 2) = (2 * phi 0 * (z * w.2 / m)) ^ (k + 1) * (2 * z * w.2) := by
        simp only [c₁]
        ring
      rw [e2]
      exact mul_le_mul_of_nonneg_right hb (by linarith)
    · have e : (fun U ↦ S.indicator g (U, w)) = fun _ ↦ 0 :=
        funext fun U ↦ indicator_of_notMem (fun h : (U, w) ∈ S ↦ hX h.2) _
      have hG0 : G w = 0 := indicator_of_notMem (show w ∉ T from hX) _
      rw [e, integral_zero]
      exact le_of_eq hG0.symm
  have hstep1 : ∫ v, S.indicator g v ∂productGaussian (k + 1) ≤
      ∫ w, G w ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [productGaussian] at hF ⊢
    rw [integral_prod_symm _ hF]
    exact integral_mono hF.integral_prod_right hG hinner
  have hinner2 : ∀ ζ : ℝ, ∫ X, G (X, ζ) ∂gaussianReal 0 1 ≤
      4 * phi 0 * (z / m) * c₁ * |ζ| ^ (k + 3) := by
    intro ζ
    by_cases hc : 0 < z * ζ / m
    · have hζ : 0 < ζ := by
        by_contra hn
        push Not at hn
        have : z * ζ / m ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz hn) hm.le
        linarith
      have e : (fun X ↦ G (X, ζ)) =
          (Ioo (-(2 * (z * ζ / m))) (2 * (z * ζ / m))).indicator (fun _ ↦ c₁ * ζ ^ (k + 2)) := by
        funext X
        simp only [G, T]
        by_cases hX : |X| < 2 * (z * ζ / m)
        · rw [indicator_of_mem (show (X, ζ) ∈ {w : ℝ × ℝ | |w.1| < 2 * (z * w.2 / m)} from hX),
            indicator_of_mem (abs_lt.1 hX)]
        · rw [indicator_of_notMem (show (X, ζ) ∉ {w : ℝ × ℝ | |w.1| < 2 * (z * w.2 / m)} from hX),
            indicator_of_notMem (fun h ↦ hX (abs_lt.2 h))]
      rw [e, integral_indicator_const _ measurableSet_Ioo, smul_eq_mul]
      have hb := gaussianReal_real_Ioo_le (a := -(2 * (z * ζ / m))) (b := 2 * (z * ζ / m))
        (by linarith)
      have e2 : 4 * phi 0 * (z / m) * c₁ * |ζ| ^ (k + 3) =
          phi 0 * (2 * (z * ζ / m) - -(2 * (z * ζ / m))) * (c₁ * ζ ^ (k + 2)) := by
        rw [abs_of_pos hζ]
        ring
      rw [e2]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    · push Not at hc
      have e : (fun X ↦ G (X, ζ)) = fun _ ↦ 0 := by
        funext X
        simp only [G, T]
        refine indicator_of_notMem (fun h ↦ ?_) _
        have : |X| < 2 * (z * ζ / m) := h
        linarith [abs_nonneg X]
      rw [e, integral_zero]
      positivity
  have hstep2 : ∫ w, G w ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
      4 * phi 0 * (z / m) * c₁ * I := by
    rw [integral_prod_symm _ hG]
    exact (integral_mono hG.integral_prod_right
      ((integrable_abs_pow_gaussianReal (k + 3)).const_mul _) hinner2).trans
      (le_of_eq (integral_const_mul _ _))
  have e3 : 4 * phi 0 * (z / m) * c₁ * I = K₀ * z ^ (k + 3) := by
    simp only [c₁, K₀]
    ring
  have hz3 : 0 ≤ z ^ (k + 3) := pow_nonneg hz _
  calc antipodeCorrection (k := k) m 0 a z ≤ ∫ v, S.indicator g v ∂productGaussian (k + 1) := hK
    _ ≤ K₀ * z ^ (k + 3) := by linarith
    _ ≤ (K₀ + 1) * z ^ (k + 3) := by nlinarith

end B0071
