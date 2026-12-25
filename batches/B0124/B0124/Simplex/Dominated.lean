module

public import B0124.Simplex.Limit

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem integrable_exp_neg_mul_exp_neg_exp_div_four {c : ℝ} (hc : 0 < c) :
    Integrable fun s ↦ exp (-(c * s)) * exp (-exp (-(3 / 4 * s)) / 4) := by
  have hG := ((integrable_exp_neg_mul_exp_neg_exp (c := 4 * c / 3) (by positivity)).comp_add_right
    (log 4)).comp_mul_left' (show (3 / 4 : ℝ) ≠ 0 by norm_num)
  refine (hG.const_mul (exp (4 * c / 3 * log 4))).congr (ae_of_all _ fun s ↦ ?_)
  dsimp only
  have h4 : exp (-(3 / 4 * s + log 4)) = exp (-(3 / 4 * s)) / 4 := by
    rw [neg_add, exp_add, exp_neg (log 4), exp_log (by norm_num)]
    ring
  rw [h4, neg_div, ← mul_assoc, ← exp_add]
  congr 2
  ring

theorem exp_neg_mul_gaussianTail_le {k : ℕ} {b : ℝ} (hb : 0 < b) (hbk : gaussianTail b = 1 / k)
    (hk : 0 < k) {s : ℝ} (hs : -(b ^ 2 / 2) ≤ s) :
    exp (-((k : ℝ) * gaussianTail (b + s / b) / 4)) ≤
      exp (1 / 4) * exp (-exp (-(3 / 4 * s)) / 4) := by
  rcases le_or_gt 0 s with h0 | h0
  · have h1 : exp (-((k : ℝ) * gaussianTail (b + s / b) / 4)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (mul_nonneg (Nat.cast_nonneg k)
        (gaussianTail_nonneg _)) (by norm_num)))
    have h2 : exp (-(3 / 4 * s)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h3 : 1 ≤ exp (1 / 4) * exp (-exp (-(3 / 4 * s)) / 4) := by
      rw [← exp_add]
      exact one_le_exp (by linarith)
    linarith
  · have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hl := le_gaussianTail_add (x := b) (y := s / b)
      (div_nonpos_of_nonpos_of_nonneg h0.le hb.le)
    rw [hbk] at hl
    have hlow : exp (-(3 / 4 * s)) ≤ (k : ℝ) * gaussianTail (b + s / b) := by
      have e1 : exp (-(b * (s / b)) - (s / b) ^ 2 / 2) * (1 / k) * k =
          exp (-(b * (s / b)) - (s / b) ^ 2 / 2) := by field_simp
      have h2 : exp (-(3 / 4 * s)) ≤ exp (-(b * (s / b)) - (s / b) ^ 2 / 2) := by
        refine exp_le_exp.2 ?_
        have e2 : b * (s / b) = s := by field_simp
        have e3 : (s / b) ^ 2 = s ^ 2 / b ^ 2 := by rw [div_pow]
        rw [e2, e3]
        have h4 : s ^ 2 / b ^ 2 / 2 ≤ -s / 4 := by
          rw [div_div, div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      have h5 := mul_le_mul_of_nonneg_right hl hkr.le
      rw [e1] at h5
      linarith
    have h6 : exp (-((k : ℝ) * gaussianTail (b + s / b) / 4)) ≤ exp (-exp (-(3 / 4 * s)) / 4) :=
      exp_le_exp.2 (by linarith)
    have h7 : exp (-exp (-(3 / 4 * s)) / 4) ≤ exp (1 / 4) * exp (-exp (-(3 / 4 * s)) / 4) :=
      le_mul_of_one_le_left (exp_pos _).le (one_le_exp (by norm_num))
    linarith

theorem bivariateNormalLowerOrthant_pow_le {ρ : ℝ} (hρ : ρ ^ 2 < 1) {k : ℕ} (hk : 2 ≤ k) (x y : ℝ) :
    bivariateNormalLowerOrthant ρ x y ^ (k - 1) ≤
      exp (-((k : ℝ) * gaussianTail x / 4)) * exp (-((k : ℝ) * gaussianTail y / 4)) := by
  have hJ0 := bivariateNormalLowerOrthant_nonneg ρ x y
  have hJ : bivariateNormalLowerOrthant ρ x y ≤ 1 - (gaussianTail x + gaussianTail y) / 2 := by
    linarith [bivariateNormalLowerOrthant_le_left ρ x y,
      bivariateNormalLowerOrthant_le_right hρ x y]
  have h1 := pow_le_pow_left₀ hJ0 (hJ.trans (one_sub_le_exp_neg _)) (k - 1)
  rw [← exp_nat_mul] at h1
  rw [← exp_add]
  refine h1.trans (exp_le_exp.2 ?_)
  have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [hk1]
  have hx := gaussianTail_nonneg x
  have hy := gaussianTail_nonneg y
  nlinarith

theorem abs_integrand_le {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) {k : ℕ} (hk : 2 ≤ k) {b : ℝ}
    (hb1 : 1 ≤ b) (hbk : gaussianTail b = 1 / k) (s t : ℝ) :
    |((k : ℝ) * phi b / b) ^ 2 * exp (-(1 / (1 + ρ) * (s + t)) -
        (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2)) *
      ((Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) s *
        ((Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) t *
          bivariateNormalLowerOrthant ρ (b + s / b) (b + t / b) ^ (k - 1)))| ≤
      2 * exp (1 / 4) * (exp (-(1 / (1 + ρ) * s)) * exp (-exp (-(3 / 4 * s)) / 4)) *
        (2 * exp (1 / 4) * (exp (-(1 / (1 + ρ) * t)) * exp (-exp (-(3 / 4 * t)) / 4))) := by
  have hρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hb0 : 0 < b := by linarith
  have hk0 : 0 < k := by omega
  have hT := gaussianTail_pos b
  have hP0 : 0 ≤ (k : ℝ) * phi b / b := div_nonneg (mul_nonneg (Nat.cast_nonneg k)
    (phi_nonneg b)) hb0.le
  have hP2 : (k : ℝ) * phi b / b ≤ 2 := by
    have e : (k : ℝ) * phi b / b = phi b / (b * gaussianTail b) := by
      rw [hbk]
      field_simp
    rw [e]
    have := phi_div_mul_gaussianTail_le hb0
    have : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
    linarith
  have hP : ((k : ℝ) * phi b / b) ^ 2 ≤ 4 := by nlinarith
  have hX : exp (-(1 / (1 + ρ) * (s + t)) -
      (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2)) ≤
        exp (-(1 / (1 + ρ) * s)) * exp (-(1 / (1 + ρ) * t)) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have hQ : 0 ≤ (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2) := by
      refine div_nonneg ?_ (by positivity)
      nlinarith [sq_nonneg (s - ρ * t), sq_nonneg t]
    nlinarith
  have hY : (Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) s *
      ((Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) t *
        bivariateNormalLowerOrthant ρ (b + s / b) (b + t / b) ^ (k - 1)) ≤
      exp (1 / 4) * exp (-exp (-(3 / 4 * s)) / 4) *
        (exp (1 / 4) * exp (-exp (-(3 / 4 * t)) / 4)) := by
    have hR : 0 ≤ exp (1 / 4) * exp (-exp (-(3 / 4 * s)) / 4) *
        (exp (1 / 4) * exp (-exp (-(3 / 4 * t)) / 4)) := by positivity
    by_cases hs : s ∈ Ici (-(b ^ 2 / 2))
    · by_cases ht : t ∈ Ici (-(b ^ 2 / 2))
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem ht]
        simp only [Pi.one_apply, one_mul]
        refine (bivariateNormalLowerOrthant_pow_le (by nlinarith) hk _ _).trans ?_
        exact mul_le_mul (exp_neg_mul_gaussianTail_le hb0 hbk hk0 hs)
          (exp_neg_mul_gaussianTail_le hb0 hbk hk0 ht) (exp_pos _).le (by positivity)
      · rw [Set.indicator_of_notMem ht, zero_mul, mul_zero]
        exact hR
    · rw [Set.indicator_of_notMem hs, zero_mul]
      exact hR
  have hY0 : 0 ≤ (Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) s *
      ((Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) t *
        bivariateNormalLowerOrthant ρ (b + s / b) (b + t / b) ^ (k - 1)) :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (pow_nonneg (bivariateNormalLowerOrthant_nonneg _ _ _) _))
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le) hY0)]
  calc ((k : ℝ) * phi b / b) ^ 2 * exp (-(1 / (1 + ρ) * (s + t)) -
        (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2)) *
      ((Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) s *
        ((Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) t *
          bivariateNormalLowerOrthant ρ (b + s / b) (b + t / b) ^ (k - 1))) ≤
      4 * (exp (-(1 / (1 + ρ) * s)) * exp (-(1 / (1 + ρ) * t))) *
        (exp (1 / 4) * exp (-exp (-(3 / 4 * s)) / 4) *
          (exp (1 / 4) * exp (-exp (-(3 / 4 * t)) / 4))) :=
      mul_le_mul (mul_le_mul hP hX (exp_pos _).le (by norm_num)) hY hY0 (by positivity)
    _ = _ := by ring

theorem tendsto_integrand {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) {b : ℕ → ℝ}
    (hb : ∀ k : ℕ, 2 ≤ k → gaussianTail (b k) = 1 / k) (s t : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) * phi (b k) / b k) ^ 2 * exp (-(1 / (1 + ρ) * (s + t)) -
        (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2) * b k ^ 2)) *
      ((Ici (-(b k ^ 2 / 2))).indicator (1 : ℝ → ℝ) s *
        ((Ici (-(b k ^ 2 / 2))).indicator (1 : ℝ → ℝ) t *
          bivariateNormalLowerOrthant ρ (b k + s / b k) (b k + t / b k) ^ (k - 1)))) atTop
      (𝓝 (exp (-(1 / (1 + ρ) * s)) * exp (-exp (-s)) *
        (exp (-(1 / (1 + ρ) * t)) * exp (-exp (-t))))) := by
  have hbt := tendsto_threshold hb
  have h1 := (tendsto_mul_phi_div_threshold hb).pow 2
  have hq : Tendsto (fun k : ℕ ↦ (s ^ 2 - 2 * ρ * s * t + t ^ 2) /
      (2 * (1 - ρ ^ 2) * b k ^ 2)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp hbt).pow 2).const_mul
      ((s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2)))
    rw [zero_pow two_ne_zero, mul_zero] at h
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_apply, inv_pow]
    rw [← div_eq_mul_inv, div_div]
  have h2 := ((tendsto_const_nhds (x := -(1 / (1 + ρ) * (s + t)))).sub hq).rexp
  rw [sub_zero] at h2
  have hsq : Tendsto (fun k ↦ b k ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hbt
  have hI : ∀ u : ℝ, Tendsto (fun k : ℕ ↦ (Ici (-(b k ^ 2 / 2))).indicator (1 : ℝ → ℝ) u)
      atTop (𝓝 1) := fun u ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsq.eventually_ge_atTop (2 * |u|)] with k hk
    have hmem : u ∈ Ici (-(b k ^ 2 / 2)) := by
      simp only [mem_Ici]
      linarith [neg_abs_le u]
    rw [Set.indicator_of_mem hmem]
    rfl
  have h4 := tendsto_bivariateNormalLowerOrthant_pow hρ1 hρ2 hb s t
  have hall := (h1.mul h2).mul ((hI s).mul ((hI t).mul h4))
  have e : (1 : ℝ) ^ 2 * exp (-(1 / (1 + ρ) * (s + t))) * (1 * (1 * exp (-(exp (-s) +
      exp (-t))))) = exp (-(1 / (1 + ρ) * s)) * exp (-exp (-s)) *
        (exp (-(1 / (1 + ρ) * t)) * exp (-exp (-t))) := by
    simp only [one_pow, one_mul, ← exp_add]
    congr 1
    ring
  rw [e] at hall
  exact hall

theorem measurable_integrand {ρ : ℝ} (k : ℕ) (b : ℝ) :
    Measurable fun z : ℝ × ℝ ↦ ((k : ℝ) * phi b / b) ^ 2 * exp (-(1 / (1 + ρ) * (z.1 + z.2)) -
        (z.1 ^ 2 - 2 * ρ * z.1 * z.2 + z.2 ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2)) *
      ((Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) z.1 *
        ((Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ) z.2 *
          bivariateNormalLowerOrthant ρ (b + z.1 / b) (b + z.2 / b) ^ (k - 1))) := by
  have hI : Measurable ((Ici (-(b ^ 2 / 2))).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Ici
  refine (measurable_const.mul (Measurable.exp (by fun_prop))).mul
    ((hI.comp measurable_fst).mul ((hI.comp measurable_snd).mul ?_))
  exact ((measurable_bivariateNormalLowerOrthant ρ).comp
    ((measurable_const.add (measurable_fst.div_const b)).prodMk
      (measurable_const.add (measurable_snd.div_const b)))).pow_const _

theorem tendsto_integral_integrand {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) {b : ℕ → ℝ}
    (hb : ∀ k : ℕ, 2 ≤ k → gaussianTail (b k) = 1 / k) :
    Tendsto (fun k : ℕ ↦ ∫ s, ∫ t, ((k : ℝ) * phi (b k) / b k) ^ 2 *
      exp (-(1 / (1 + ρ) * (s + t)) -
        (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2) * b k ^ 2)) *
      ((Ici (-(b k ^ 2 / 2))).indicator (1 : ℝ → ℝ) s *
        ((Ici (-(b k ^ 2 / 2))).indicator (1 : ℝ → ℝ) t *
          bivariateNormalLowerOrthant ρ (b k + s / b k) (b k + t / b k) ^ (k - 1)))) atTop
      (𝓝 (Gamma (1 / (1 + ρ)) ^ 2)) := by
  have ha : 0 < 1 / (1 + ρ) := by
    have : 0 < 1 + ρ := by linarith
    positivity
  have hbt := tendsto_threshold hb
  set D : ℝ → ℝ := fun s ↦
    2 * exp (1 / 4) * (exp (-(1 / (1 + ρ) * s)) * exp (-exp (-(3 / 4 * s)) / 4)) with hD
  have hDi : Integrable D := (integrable_exp_neg_mul_exp_neg_exp_div_four ha).const_mul _
  have hDD : Integrable (fun z : ℝ × ℝ ↦ D z.1 * D z.2) ((volume : Measure ℝ).prod volume) :=
    hDi.mul_prod hDi
  have hev : ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ 1 ≤ b k :=
    (eventually_ge_atTop 2).and (hbt.eventually_ge_atTop 1)
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ).prod
    volume) (fun z : ℝ × ℝ ↦ D z.1 * D z.2)
    (F := fun (k : ℕ) (z : ℝ × ℝ) ↦ ((k : ℝ) * phi (b k) / b k) ^ 2 *
      exp (-(1 / (1 + ρ) * (z.1 + z.2)) -
        (z.1 ^ 2 - 2 * ρ * z.1 * z.2 + z.2 ^ 2) / (2 * (1 - ρ ^ 2) * b k ^ 2)) *
      ((Ici (-(b k ^ 2 / 2))).indicator (1 : ℝ → ℝ) z.1 *
        ((Ici (-(b k ^ 2 / 2))).indicator (1 : ℝ → ℝ) z.2 *
          bivariateNormalLowerOrthant ρ (b k + z.1 / b k) (b k + z.2 / b k) ^ (k - 1))))
    (f := fun z ↦ exp (-(1 / (1 + ρ) * z.1)) * exp (-exp (-z.1)) *
        (exp (-(1 / (1 + ρ) * z.2)) * exp (-exp (-z.2))))
    (Eventually.of_forall fun k ↦ (measurable_integrand k (b k)).aestronglyMeasurable)
    (by
      filter_upwards [hev] with k hk
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_integrand_le hρ1 hρ2 hk.1 hk.2 (hb k hk.1) z.1 z.2) hDD
    (ae_of_all _ fun z ↦ tendsto_integrand hρ1 hρ2 hb z.1 z.2)
  rw [integral_prod_mul (fun s ↦ exp (-(1 / (1 + ρ) * s)) * exp (-exp (-s)))
    (fun t ↦ exp (-(1 / (1 + ρ) * t)) * exp (-exp (-t))),
    integral_exp_neg_mul_exp_neg_exp ha, ← sq] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with k hk
  refine integral_prod _ ?_
  refine hDD.mono' (measurable_integrand k (b k)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_integrand_le hρ1 hρ2 hk.1 hk.2 (hb k hk.1) z.1 z.2

end B0124
