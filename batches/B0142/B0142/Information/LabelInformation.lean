module

public import B0142.Information.Asymptotics
public import B0142.Information.Gram
public import B0142.Information.Upper
public import B0142.Limit.Divergence

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

theorem norms_and_sums_of_inner_eq {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hm1 : ∑ i, m i = 1)
    {c : ℝ} {D : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin D)}
    (hv : ∀ i j, ⟪v i, v j⟫ = c * ((if i = j then 1 / m i else 0) - 1)) :
    (∀ i, ‖v i‖ ^ 2 = c * (1 / m i - 1)) ∧ ∑ i, m i • v i = 0 ∧
      ∑ i, ∑ j, m i * m j * ⟪v i, v j⟫ ^ 2 = c ^ 2 * ((n : ℝ) - 1) ∧
      ∑ i, m i * (‖v i‖ ^ 2 / 2) = c * ((n : ℝ) - 1) / 2 := by
  classical
  have hn : ∀ i, ‖v i‖ ^ 2 = c * (1 / m i - 1) := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq, hv]
    simp
  refine ⟨hn, ?_, ?_, ?_⟩
  · have hj : ∀ j, ⟪∑ i, m i • v i, v j⟫ = 0 := fun j ↦ by
      rw [sum_inner]
      simp_rw [real_inner_smul_left, hv]
      have e : ∀ i, m i * (c * ((if i = j then 1 / m i else 0) - 1)) =
          c * ((if i = j then 1 else 0) - m i) := fun i ↦ by
        split_ifs with h
        · subst h
          field_simp [(hm i).ne']
        · ring
      simp_rw [e]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hm1]
      simp
    have h0 : ⟪∑ i, m i • v i, ∑ i, m i • v i⟫ = 0 := by
      conv_lhs => rw [inner_sum]
      simp_rw [real_inner_smul_right, hj, mul_zero, Finset.sum_const_zero]
    exact inner_self_eq_zero.1 h0
  · have h1 : ∀ i j, m i * m j * ⟪v i, v j⟫ ^ 2 =
        c ^ 2 * ((if i = j then 1 - 2 * m i else 0) + m i * m j) := fun i j ↦ by
      rw [hv]
      split_ifs with h
      · subst h
        field_simp [(hm i).ne']
        ring
      · ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib]
    have s1 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then 1 - 2 * m i else 0) = n - 2 := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hm1]
    have s2 : ∑ i, ∑ j, m i * m j = 1 := by
      simp_rw [← Finset.mul_sum, hm1, mul_one, hm1]
    rw [s1, s2]
    ring
  · simp_rw [hn]
    have e : ∀ i, m i * (c * (1 / m i - 1) / 2) = c / 2 - c / 2 * m i := fun i ↦ by
      field_simp [(hm i).ne']
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm1]
    simp
    ring

set_option maxHeartbeats 1000000 in
theorem information_lower {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hm1 : ∑ i, m i = 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ x : Fin n → EuclideanSpace ℝ (Fin (n - 1)),
        (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (B : Ω → Fin n) (G : Ω → EuclideanSpace ℝ (Fin (n - 1))), Measurable B ∧
          Measurable G ∧ (∀ i, P (B ⁻¹' {i}) = ENNReal.ofReal (m i)) ∧
          P.map G = stdGaussian (EuclideanSpace ℝ (Fin (n - 1))) ∧ IndepFun G B P) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (B : Ω → Fin n) (G : Ω → EuclideanSpace ℝ (Fin (n - 1))), Measurable B →
          Measurable G → (∀ i, P (B ⁻¹' {i}) = ENNReal.ofReal (m i)) →
          P.map G = stdGaussian (EuclideanSpace ℝ (Fin (n - 1))) → IndepFun G B P →
          let Y : Ω → EuclideanSpace ℝ (Fin (n - 1)) := fun ω ↦ x (B ω) + G ω
          klDiv (stdGaussian (EuclideanSpace ℝ (Fin (n - 1)))) (P.map Y) ≤ ENNReal.ofReal ε ∧
          klDiv (P.map Y) (stdGaussian (EuclideanSpace ℝ (Fin (n - 1)))) ≤ ENNReal.ofReal ε ∧
          ENNReal.ofReal ((1 - η) * √(((n : ℝ) - 1) * ε)) ≤ mutualInformation P B Y := by
  obtain ⟨m₀, hm₀, hm₀m⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ i, m₀ ≤ m i := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨Finset.univ.inf' hne m, (Finset.lt_inf'_iff hne).2 fun i _ ↦ hm i,
      fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set c : ℝ := 4 * m₀ with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨v, hv⟩ := exists_gram_vectors (n := n) (by omega) hm hm1 hc0.le
  obtain ⟨hvn, hv0, hA, hB⟩ := norms_and_sums_of_inner_eq hm hm1 hv
  have hv2 : ∀ i, ‖v i‖ ≤ 2 := fun i ↦ by
    have h1 : ‖v i‖ ^ 2 ≤ 4 := by
      rw [hvn]
      have h2 : c * (1 / m i) ≤ 4 := by
        rw [hc, mul_one_div, div_le_iff₀ (hm i)]
        linarith [hm₀m i]
      nlinarith
    nlinarith [norm_nonneg (v i)]
  have hψf := tendsto_divergence_atomicMixture hm hm1 hv2 hv0 measurable_klFun
    (fun s hs ↦ ⟨klFun_nonneg (by linarith),
      (klFun_le_sq (by linarith)).trans (by nlinarith [sq_nonneg (s - 1)])⟩)
    (fun s hs ↦ abs_klFun_sub_le hs)
  have hψr := tendsto_divergence_atomicMixture hm hm1 hv2 hv0 (ψ := fun s ↦ s - 1 - log s)
    ((measurable_id.sub_const 1).sub measurable_log)
    (fun s hs ↦ ⟨by
      have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)
      linarith, sub_one_sub_log_le_sq hs⟩)
    (fun s hs ↦ (abs_sub_one_sub_log_sub_le hs).trans
      (by nlinarith [pow_nonneg (abs_nonneg (s - 1)) 3]))
  rw [hA] at hψf hψr
  set a : ℝ := c ^ 2 * ((n : ℝ) - 1) / 4 with ha
  set b : ℝ := c * ((n : ℝ) - 1) / 2 with hb
  set α : ℝ := c * √((n : ℝ) - 1) / 2 with hα
  have hs1 : 0 < √((n : ℝ) - 1) := Real.sqrt_pos.2 hn1
  have hsq1 : √((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hn1.le
  have hα0 : 0 < α := div_pos (mul_pos hc0 hs1) two_pos
  have haα : a = α ^ 2 := by
    have e : α ^ 2 = c ^ 2 * √((n : ℝ) - 1) ^ 2 / 4 := by
      rw [hα]
      ring
    rw [ha, e, hsq1]
  have hbα : b = α * √((n : ℝ) - 1) := by
    rw [hb, hα, show c * √((n : ℝ) - 1) / 2 * √((n : ℝ) - 1) =
      c * √((n : ℝ) - 1) ^ 2 / 2 by ring, hsq1]
  have ha0 : 0 < a := by rw [haα]; positivity
  have hb0 : 0 < b := div_pos (mul_pos hc0 hn1) two_pos
  set η' : ℝ := min η (1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' ≤ 1 / 2 := min_le_right _ _
  have hη'η : η' ≤ η := min_le_left _ _
  set θ : ℝ := 1 - η' / 2 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  set ζ : ℝ := η' * b / 4 with hζ
  have hζ0 : 0 < ζ := by positivity
  have hζb : ζ ≤ b := by rw [hζ]; nlinarith
  have hlt : a < a / θ := by
    rw [lt_div_iff₀ hθ0]
    nlinarith
  have ev1 := hψf.eventually (gt_mem_nhds hlt)
  have ev2 := hψr.eventually (gt_mem_nhds hlt)
  have ev3 := eventually_information_atomicMixture_ge hm hm1 hv2 hv0 hζ0 (by rw [hB]; exact hζb)
  obtain ⟨t₀, ht₀, hall⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (ev1.and (ev2.and ev3))
  refine ⟨a * t₀ ^ 4 / 2, by positivity, fun ε hε hεδ ↦ ?_⟩
  have hq : 0 < θ * ε / a := by positivity
  set t := √(√(θ * ε / a)) with ht
  have ht0 : 0 < t := by positivity
  have ht2 : t ^ 2 = √(θ * ε / a) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t ^ 4 = θ * ε / a := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2, Real.sq_sqrt hq.le]
  have htt₀ : t < t₀ := by
    have h1 : t ^ 4 < t₀ ^ 4 := by
      rw [ht4, div_lt_iff₀ ha0]
      have h2 : θ * ε ≤ θ * (a * t₀ ^ 4 / 2) := mul_le_mul_of_nonneg_left hεδ hθ0.le
      have h3 : 0 < a * t₀ ^ 4 := by positivity
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 4 ht₀.le h1
  obtain ⟨h1, h2, h3⟩ := hall ⟨ht0, htt₀⟩
  rw [hB] at h3
  have hJ : ∀ J : ℝ, J / t ^ 4 < a / θ → J ≤ ε := fun J hJ ↦ by
    rw [div_lt_div_iff₀ (by positivity) hθ0, ht4] at hJ
    have e : a * (θ * ε / a) = θ * ε := by field_simp
    rw [e] at hJ
    nlinarith
  have hineq : (1 - η) * √(((n : ℝ) - 1) * ε) ≤ (b - ζ) * t ^ 2 := by
    have hX : √(((n : ℝ) - 1) * ε) = √((n : ℝ) - 1) * √ε := Real.sqrt_mul hn1.le ε
    have ht2' : t ^ 2 = √θ * √ε / α := by
      rw [ht2, Real.sqrt_div (mul_nonneg hθ0.le hε.le), Real.sqrt_mul hθ0.le, haα,
        Real.sqrt_sq hα0.le]
    have hbz : (b - ζ) * t ^ 2 = (1 - η' / 4) * √θ * (√((n : ℝ) - 1) * √ε) := by
      rw [ht2', hζ, hbα]
      field_simp
    have hθs : θ ≤ √θ := Real.le_sqrt_of_sq_le (by nlinarith)
    have hco : 1 - η ≤ (1 - η' / 4) * √θ := by
      have h4 : 1 - η ≤ (1 - η' / 4) * θ := by rw [hθ]; nlinarith
      have h5 : (1 - η' / 4) * θ ≤ (1 - η' / 4) * √θ :=
        mul_le_mul_of_nonneg_left hθs (by linarith)
      linarith
    rw [hX, hbz]
    exact mul_le_mul_of_nonneg_right hco (mul_nonneg hs1.le (Real.sqrt_nonneg _))
  refine ⟨fun i ↦ t • v i, ?_, ?_⟩
  · obtain ⟨Ω, _, P, _, B, G, hB', hG, hBs, hGlaw, hind⟩ := exists_label_law hm hm1 (n - 1)
    exact ⟨Ω, inferInstance, P, inferInstance, B, G, hB', hG, hBs, hGlaw, hind⟩
  · intro Ω _ P _ B G hBm hGm hBs hGlaw hind
    have hBr : ∀ i, P.real (B ⁻¹' {i}) = m i := fun i ↦ by
      rw [measureReal_def, hBs i, ENNReal.toReal_ofReal (hm i).le]
    obtain ⟨hk1, hk2⟩ := klDiv_atomicMixture_eq hBm hGm hGlaw hind hBr (fun i ↦ (hm i).le) hm1
      (fun i ↦ t • v i)
    have hmi := mutualInformation_atomicMixture_eq hBm hGm hGlaw hind hBr hm (fun i ↦ t • v i)
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [hk2]
      exact ENNReal.ofReal_le_ofReal (hJ _ h2)
    · rw [hk1]
      exact ENNReal.ofReal_le_ofReal (hJ _ h1)
    · rw [hmi]
      exact le_trans (ENNReal.ofReal_le_ofReal hineq) h3

theorem label_information : Statements.LabelInformation := by
  intro n hn m hm hm1 η hη
  obtain ⟨δ₁, hδ₁, h₁⟩ := information_upper hn hm hm1 hη measurable_klFun
    (fun s hs hs2 ↦ sq_sub_one_div_four_le_klFun hs hs2) (fun s hs ↦ div_eight_le_klFun hs)
    (fun s hs ↦ abs_klFun_sub_le hs)
  obtain ⟨δ₂, hδ₂, h₂⟩ := information_upper hn hm hm1 hη (ψ := fun s ↦ s - 1 - log s)
    ((measurable_id.sub_const 1).sub Real.measurable_log)
    (fun s hs hs2 ↦ sq_sub_one_div_four_le_of_le_two hs hs2)
    (fun s hs ↦ div_eight_le_of_two_le hs)
    (fun s hs ↦ (abs_sub_one_sub_log_sub_le hs).trans (by
      nlinarith [pow_nonneg (abs_nonneg (s - 1)) 3]))
  obtain ⟨δ₃, hδ₃, h₃⟩ := information_lower hn hm hm1 hη
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun ε hε hεδ ↦
    ⟨?_, h₃ ε hε (hεδ.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩
  intro d Ω _ P _ B X G hB hX hG hBm hGlaw hind hkl
  have hT : Measurable fun ω ↦ (B ω, X ω) := hB.prodMk hX
  obtain ⟨hk1, hk2⟩ : klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ y, ENNReal.ofReal (klFun (marginalDensity P X y))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
      klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)) =
      ∫⁻ y, ENNReal.ofReal (marginalDensity P X y - 1 - log (marginalDensity P X y))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    klDiv_map_add_eq (T := fun ω ↦ (B ω, X ω)) (χ := Prod.snd) hT hG measurable_snd hGlaw hind
  have hSm : Measurable (marginalDensity P X) := measurable_marginalDensity hX
  have hSpos : ∀ y, 0 < marginalDensity P X y := marginalDensity_pos hX
  rcases hkl with h | h
  · rw [hk2] at h
    obtain ⟨hi, hle⟩ := integrable_of_lintegral_le
      (f := fun y ↦ marginalDensity P X y - 1 - log (marginalDensity P X y))
      ((hSm.sub_const 1).sub (Real.measurable_log.comp hSm))
      (fun y ↦ nonneg_of_divergence_bounds (ψ := fun s ↦ s - 1 - log s)
        (fun s hs hs2 ↦ sq_sub_one_div_four_le_of_le_two hs hs2)
        (fun s hs ↦ div_eight_le_of_two_le hs) (hSpos y)) hε.le h
    exact h₂ ε hε (hεδ.trans ((min_le_right _ _).trans (min_le_left _ _))) d Ω P B X G hB hX
      hG hBm hGlaw hind hi hle
  · rw [hk1] at h
    obtain ⟨hi, hle⟩ := integrable_of_lintegral_le
      (f := fun y ↦ klFun (marginalDensity P X y)) (measurable_klFun.comp hSm)
      (fun y ↦ klFun_nonneg (hSpos y).le) hε.le h
    exact h₁ ε hε (hεδ.trans (min_le_left _ _)) d Ω P B X G hB hX hG hBm hGlaw hind hi hle

end B0142
