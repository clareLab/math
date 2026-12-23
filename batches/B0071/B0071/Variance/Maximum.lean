module

public import B0071.Variance.Tensorisation

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem maxAbs_update {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    maxAbs (Function.update x i t) = max |t| (maxAbs (Function.update x i 0)) := by
  refine le_antisymm (maxAbs_le (le_max_of_le_left (abs_nonneg _)) fun l ↦ ?_) (max_le ?_ ?_)
  · by_cases hl : l = i
    · subst hl
      simp
    · rw [Function.update_of_ne hl]
      refine le_max_of_le_right ?_
      have := abs_le_maxAbs (Function.update x i 0) l
      rwa [Function.update_of_ne hl] at this
  · have := abs_le_maxAbs (Function.update x i t) i
    rwa [Function.update_self] at this
  · refine maxAbs_le (maxAbs_nonneg _) fun l ↦ ?_
    by_cases hl : l = i
    · subst hl
      simp only [Function.update_self, abs_zero]
      exact maxAbs_nonneg _
    · rw [Function.update_of_ne hl]
      have := abs_le_maxAbs (Function.update x i t) l
      rwa [Function.update_of_ne hl] at this

theorem integral_comp_maxAbs_update {k : ℕ} (i : Fin (k + 2)) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ x, G (maxAbs (Function.update x i 0)) ∂gaussianPi (k + 2) =
      ∫ U, G (maxAbs U) ∂gaussianPi (k + 1) := by
  set q := Equiv.swap (0 : Fin (k + 2)) i
  have hT := measurePreserving_signedPerm q (fun _ ↦ (1 : ℝ)) (fun _ ↦ Or.inl rfl)
  have h1 : ∀ x : Fin (k + 2) → ℝ, maxAbs (Function.update (fun l ↦ 1 * x (q l)) i 0) =
      maxAbs (Function.update x 0 0) := by
    intro x
    have e : Function.update (fun l ↦ 1 * x (q l)) i 0 =
        fun l ↦ 1 * (Function.update x 0 0) (q l) := by
      funext l
      by_cases hl : l = i
      · subst hl
        simp [q, Equiv.swap_apply_right]
      · have hql : q l ≠ 0 := by
          intro h
          have h'' : q (q l) = l := Equiv.swap_apply_self 0 i l
          rw [h] at h''
          simp only [q, Equiv.swap_apply_left] at h''
          exact hl h''.symm
        simp [Function.update_of_ne hl, Function.update_of_ne hql]
    rw [e, maxAbs_signedPerm q _ (fun _ ↦ Or.inl rfl)]
  have h2 : ∀ x : Fin (k + 2) → ℝ, maxAbs (Function.update x 0 0) = maxAbs (Fin.tail x) := by
    intro x
    rw [maxAbs_eq_max, Function.update_self, abs_zero, Fin.tail_update_zero,
      max_eq_right (maxAbs_nonneg _)]
  have hm : Measurable fun x : Fin (k + 2) → ℝ ↦ G (maxAbs (Function.update x i 0)) :=
    hG.comp ((measurable_maxAbs _).comp (by exact measurable_update_left))
  rw [← integral_comp_of_measurePreserving hT hm.aestronglyMeasurable]
  simp only [h1, h2]
  exact integral_comp_of_measurePreserving (measurePreserving_tail (k + 1))
    (hG.comp (measurable_maxAbs _)).aestronglyMeasurable

theorem maxAbs_le_one_add_sum {N : ℕ} (x : Fin N → ℝ) : maxAbs x ≤ 1 + ∑ i, x i ^ 2 := by
  have h := maxAbs_sq_le x
  nlinarith [sq_nonneg (maxAbs x - 1)]

theorem variance_maxAbs_le (k : ℕ) :
    ∫ x, maxAbs x ^ 2 ∂gaussianPi (k + 2) - (∫ x, maxAbs x ∂gaussianPi (k + 2)) ^ 2 ≤ 1 / 2 := by
  have hBm : ∀ i : Fin (k + 2),
      Measurable fun x : Fin (k + 2) → ℝ ↦ normalTail (maxAbs (Function.update x i 0)) :=
    fun i ↦ continuous_normalTail.measurable.comp
      ((measurable_maxAbs _).comp (by exact measurable_update_left))
  have h := variance_le_sum_coordVariance (k + 2) maxAbs 1 (measurable_maxAbs _)
    (fun x ↦ by rw [abs_of_nonneg (maxAbs_nonneg x), one_mul]; exact maxAbs_le_one_add_sum x)
    (fun i x ↦ normalTail (maxAbs (Function.update x i 0))) hBm
    (fun i ↦ (integrable_const (1 : ℝ)).mono' (hBm i).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (normalTail_nonneg _)]
        exact normalTail_le_one _))
    (fun i ↦ ae_of_all _ fun x ↦ by
      set r := maxAbs (Function.update x i 0)
      have e : ∀ t, maxAbs (Function.update x i t) = max |t| r := fun t ↦ maxAbs_update x i t
      simp only [coordVariance, e]
      exact variance_max_abs_le (maxAbs_nonneg _))
  refine h.trans (le_of_eq ?_)
  simp_rw [integral_comp_maxAbs_update _ continuous_normalTail.measurable,
    integral_normalTail_maxAbs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem variance_maxAbs_sq_le (k : ℕ) :
    ∫ x, (maxAbs x ^ 2) ^ 2 ∂gaussianPi (k + 2) - (∫ x, maxAbs x ^ 2 ∂gaussianPi (k + 2)) ^ 2 ≤
      2 * ∫ x, maxAbs x ^ 2 ∂gaussianPi (k + 2) := by
  set T : ℝ → ℝ := fun r ↦ 4 * (r * phi r + normalTail r)
  have hT : Continuous T := by
    simp only [T]
    fun_prop
  have hBm : ∀ i : Fin (k + 2),
      Measurable fun x : Fin (k + 2) → ℝ ↦ T (maxAbs (Function.update x i 0)) :=
    fun i ↦ hT.measurable.comp ((measurable_maxAbs _).comp (by exact measurable_update_left))
  have hTle : ∀ r, 0 ≤ r → |T r| ≤ 8 * (1 + r ^ 2) := fun r hr ↦ by
    have h1 : r * phi r ≤ r := mul_le_of_le_one_right hr (phi_le_one r)
    have h2 := normalTail_le_one r
    have h3 : 0 ≤ T r := mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg hr (phi_nonneg r)) (normalTail_nonneg r))
    rw [abs_of_nonneg h3]
    simp only [T]
    nlinarith [sq_nonneg (r - 1)]
  have h := variance_le_sum_coordVariance (k + 2) (fun x ↦ maxAbs x ^ 2) 1
    ((measurable_maxAbs _).pow_const 2)
    (fun x ↦ by rw [abs_of_nonneg (sq_nonneg _), one_mul]; linarith [maxAbs_sq_le x])
    (fun i x ↦ T (maxAbs (Function.update x i 0))) hBm
    (fun i ↦ integrable_of_abs_le (hBm i).aestronglyMeasurable 16 1 fun x ↦ by
      refine (hTle _ (maxAbs_nonneg _)).trans ?_
      have := maxAbs_sq_le (Function.update x i 0)
      have := sum_update_sq_le x i 0
      nlinarith)
    (fun i ↦ ae_of_all _ fun x ↦ by
      set r := maxAbs (Function.update x i 0)
      have hr : 0 ≤ r := maxAbs_nonneg _
      have e : ∀ t, maxAbs (Function.update x i t) ^ 2 = max (t ^ 2) (r ^ 2) := fun t ↦ by
        rw [maxAbs_update x i t]
        rcases le_total |t| r with h | h
        · rw [max_eq_right h, max_eq_right (by
            rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) h 2)]
        · rw [max_eq_left h, max_eq_left (by
            rw [← sq_abs t]; exact pow_le_pow_left₀ hr h 2), sq_abs]
      simp only [coordVariance, e]
      have hv := variance_max_sq_le hr
      rw [integral_Ioi_sq_mul_phi] at hv
      exact hv)
  refine h.trans (le_of_eq ?_)
  simp_rw [integral_comp_maxAbs_update _ hT.measurable]
  have hc := integral_cell_eq (k := k) (g := fun t ↦ t ^ 2) (by fun_prop) 1 1
    (fun t ↦ by rw [abs_of_nonneg (sq_nonneg _)]; linarith) zero_le_one
  beta_reduce at hc
  simp_rw [integral_Ioi_sq_mul_phi] at hc
  have hTi : Integrable (fun U : Fin (k + 1) → ℝ ↦ maxAbs U * phi (maxAbs U) +
      normalTail (maxAbs U)) (gaussianPi (k + 1)) :=
    integrable_of_abs_le (((measurable_maxAbs _).mul
      (measurable_phi.comp (measurable_maxAbs _))).add
      (continuous_normalTail.measurable.comp (measurable_maxAbs _))).aestronglyMeasurable
      2 1 fun U ↦ by
      have h1 := phi_le_one (maxAbs U)
      have h2 := normalTail_le_one (maxAbs U)
      have h3 := maxAbs_le_one_add_sum U
      have h4 : 0 ≤ maxAbs U * phi (maxAbs U) + normalTail (maxAbs U) :=
        add_nonneg (mul_nonneg (maxAbs_nonneg U) (phi_nonneg _)) (normalTail_nonneg _)
      rw [abs_of_nonneg h4, pow_one]
      have h5 : maxAbs U * phi (maxAbs U) ≤ maxAbs U :=
        mul_le_of_le_one_right (maxAbs_nonneg U) h1
      have h6 : 0 ≤ ∑ i, U i ^ 2 := sum_sq_nonneg _
      linarith
  simp only [T]
  rw [integral_const_mul, ← hc]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem moment_inequality {m1 m2 m3 m4 : ℝ} (hm1 : 0 < m1) (hmsq : 2 / 5 < m1 ^ 2)
    (hv0 : 0 ≤ m2 - m1 ^ 2) (hv : m2 - m1 ^ 2 ≤ 1 / 2) (hw : m4 - m2 ^ 2 ≤ 2 * m2)
    (hcs : (m3 - m1 * m2) ^ 2 ≤ (m4 - m2 ^ 2) * (m2 - m1 ^ 2)) :
    m3 - 2 * m1 * m2 + m1 ^ 3 < m1 := by
  set v := m2 - m1 ^ 2 with hvdef
  set c := m3 - m1 * m2
  have hb : c ^ 2 ≤ 2 * (m1 ^ 2 + v) * v := by
    calc c ^ 2 ≤ (m4 - m2 ^ 2) * v := hcs
      _ ≤ 2 * m2 * v := mul_le_mul_of_nonneg_right hw hv0
      _ = 2 * (m1 ^ 2 + v) * v := by rw [hvdef]; ring
  have hv2 : v ^ 2 ≤ 1 / 4 := by nlinarith
  have hp := mul_pos (sub_pos.2 hmsq) (by positivity : (0 : ℝ) < 1 + v ^ 2)
  have hkey : 2 * (m1 ^ 2 + v) * v < (m1 * (1 + v)) ^ 2 := by nlinarith
  have hpos : 0 < m1 * (1 + v) := by positivity
  have hc : c < m1 * (1 + v) := by nlinarith [sq_nonneg (c + m1 * (1 + v))]
  have e : m3 - 2 * m1 * m2 + m1 ^ 3 = c - m1 * v := by
    simp only [c, hvdef]
    ring
  rw [e]
  nlinarith

theorem integral_maxAbs_mul_sub_sq_lt (k : ℕ) :
    ∫ x, maxAbs x * (maxAbs x - expectedMaxAbs (k + 2)) ^ 2 ∂gaussianPi (k + 2) <
      expectedMaxAbs (k + 2) := by
  have hint : ∀ j : ℕ, Integrable (fun x : Fin (k + 2) → ℝ ↦ maxAbs x ^ j) (gaussianPi (k + 2)) :=
    fun j ↦ integrable_of_abs_le ((measurable_maxAbs _).pow_const j).aestronglyMeasurable 1 j
      fun x ↦ by
        rw [abs_of_nonneg (pow_nonneg (maxAbs_nonneg x) j), one_mul]
        exact pow_le_pow_left₀ (maxAbs_nonneg x) (maxAbs_le_one_add_sum x) j
  have hint1 : Integrable (fun x : Fin (k + 2) → ℝ ↦ maxAbs x) (gaussianPi (k + 2)) := by
    simpa using hint 1
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = ∫ x, maxAbs x ∂gaussianPi (k + 2) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = ∫ x, maxAbs x ^ 2 ∂gaussianPi (k + 2) := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = ∫ x, maxAbs x ^ 3 ∂gaussianPi (k + 2) := ⟨_, rfl⟩
  obtain ⟨m4, hm4⟩ : ∃ m4, m4 = ∫ x, maxAbs x ^ 4 ∂gaussianPi (k + 2) := ⟨_, rfl⟩
  have hpoly : ∀ a0 a1 a2 a3 a4 : ℝ, ∫ x, (a0 + a1 * maxAbs x + a2 * maxAbs x ^ 2 +
      a3 * maxAbs x ^ 3 + a4 * maxAbs x ^ 4) ∂gaussianPi (k + 2) =
      a0 + a1 * m1 + a2 * m2 + a3 * m3 + a4 * m4 := by
    intro a0 a1 a2 a3 a4
    have i1 : Integrable (fun x : Fin (k + 2) → ℝ ↦ a0 + a1 * maxAbs x) (gaussianPi (k + 2)) :=
      (integrable_const a0).add (hint1.const_mul a1)
    have i2 : Integrable (fun x : Fin (k + 2) → ℝ ↦ a0 + a1 * maxAbs x + a2 * maxAbs x ^ 2)
        (gaussianPi (k + 2)) := i1.add ((hint 2).const_mul a2)
    have i3 : Integrable (fun x : Fin (k + 2) → ℝ ↦ a0 + a1 * maxAbs x + a2 * maxAbs x ^ 2 +
        a3 * maxAbs x ^ 3) (gaussianPi (k + 2)) := i2.add ((hint 3).const_mul a3)
    rw [integral_add i3 ((hint 4).const_mul a4), integral_add i2 ((hint 3).const_mul a3),
      integral_add i1 ((hint 2).const_mul a2), integral_add (integrable_const a0)
      (hint1.const_mul a1), integral_const, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, ← hm1, ← hm2, ← hm3, ← hm4]
    simp
  have hpi : ∀ a0 a1 a2 a3 a4 : ℝ, Integrable (fun x : Fin (k + 2) → ℝ ↦ a0 + a1 * maxAbs x +
      a2 * maxAbs x ^ 2 + a3 * maxAbs x ^ 3 + a4 * maxAbs x ^ 4) (gaussianPi (k + 2)) :=
    fun a0 a1 a2 a3 a4 ↦ ((((integrable_const a0).add (hint1.const_mul a1)).add
      ((hint 2).const_mul a2)).add ((hint 3).const_mul a3)).add ((hint 4).const_mul a4)
  have hv := variance_maxAbs_le k
  have hw := variance_maxAbs_sq_le k
  have hm1e : expectedMaxAbs (k + 2) = m1 := hm1.symm
  rw [← hm1, ← hm2] at hv
  have e4 : ∫ x, (maxAbs x ^ 2) ^ 2 ∂gaussianPi (k + 2) = m4 := by
    rw [hm4]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only; ring)
  rw [e4, ← hm2] at hw
  have hv0 : 0 ≤ m2 - m1 ^ 2 := by
    have := sq_integral_le hint1 (hint 2)
    rw [← hm1, ← hm2] at this
    linarith
  have hm0 : 2 * phi 0 ≤ m1 := hm1e ▸ two_mul_phi_zero_le_expectedMaxAbs k
  have hmsq : 2 / 5 < m1 ^ 2 := by
    have h1 : 2 / π ≤ m1 ^ 2 := by
      rw [← sq_two_mul_phi_zero]
      exact pow_le_pow_left₀ (by linarith [phi_pos 0]) hm0 2
    have h2 : 2 / 5 < 2 / π := by
      apply div_lt_div_of_pos_left (by norm_num) Real.pi_pos
      linarith [Real.pi_lt_four]
    linarith
  have hmpos : 0 < m1 := lt_of_lt_of_le (by linarith [phi_pos 0]) hm0
  have hu2 : Integrable (fun x : Fin (k + 2) → ℝ ↦ (maxAbs x ^ 2 - m2) ^ 2) (gaussianPi (k + 2)) :=
    (hpi (m2 ^ 2) 0 (-2 * m2) 0 1).congr (ae_of_all _ fun x ↦ by simp only; ring)
  have hw2 : Integrable (fun x : Fin (k + 2) → ℝ ↦ (maxAbs x - m1) ^ 2) (gaussianPi (k + 2)) :=
    (hpi (m1 ^ 2) (-2 * m1) 1 0 0).congr (ae_of_all _ fun x ↦ by simp only; ring)
  have huw : Integrable (fun x : Fin (k + 2) → ℝ ↦ (maxAbs x ^ 2 - m2) * (maxAbs x - m1))
      (gaussianPi (k + 2)) :=
    (hpi (m1 * m2) (-m2) (-m1) 1 0).congr (ae_of_all _ fun x ↦ by simp only; ring)
  have hcs := sq_integral_mul_le hu2 hw2 huw
  have c1 : ∫ x, (maxAbs x ^ 2 - m2) * (maxAbs x - m1) ∂gaussianPi (k + 2) = m3 - m1 * m2 := by
    rw [integral_congr_ae (g := fun x ↦ m1 * m2 + (-m2) * maxAbs x + (-m1) * maxAbs x ^ 2 +
      1 * maxAbs x ^ 3 + 0 * maxAbs x ^ 4) (ae_of_all _ fun x ↦ by simp only; ring), hpoly]
    ring
  have c2 : ∫ x, ((maxAbs x ^ 2 - m2) ^ 2) ∂gaussianPi (k + 2) = m4 - m2 ^ 2 := by
    rw [integral_congr_ae (g := fun x ↦ m2 ^ 2 + 0 * maxAbs x + (-2 * m2) * maxAbs x ^ 2 +
      0 * maxAbs x ^ 3 + 1 * maxAbs x ^ 4) (ae_of_all _ fun x ↦ by simp only; ring), hpoly]
    ring
  have c3 : ∫ x, ((maxAbs x - m1) ^ 2) ∂gaussianPi (k + 2) = m2 - m1 ^ 2 := by
    rw [integral_congr_ae (g := fun x ↦ m1 ^ 2 + (-2 * m1) * maxAbs x + 1 * maxAbs x ^ 2 +
      0 * maxAbs x ^ 3 + 0 * maxAbs x ^ 4) (ae_of_all _ fun x ↦ by simp only; ring), hpoly]
    ring
  rw [c1, c2, c3] at hcs
  rw [hm1e, integral_congr_ae (g := fun x ↦ 0 + m1 ^ 2 * maxAbs x + (-2 * m1) * maxAbs x ^ 2 +
    1 * maxAbs x ^ 3 + 0 * maxAbs x ^ 4) (ae_of_all _ fun x ↦ by simp only; ring), hpoly]
  have := moment_inequality hmpos hmsq hv0 hv hw hcs
  linarith

end B0071
