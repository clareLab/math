module

public import B0124.Simplex.Dominated
public import B0124.Simplex.Existence

@[expose] public section

namespace B0124

open B0070 (ornsteinUhlenbeck noiseStability halfSpace)

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem tendsto_exp_sq_sub_exp {a : ℝ} :
    Tendsto (fun x : ℝ ↦ exp (a * x ^ 2 + 2 * x - exp (3 * x ^ 2 / 8))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h2 : Tendsto (fun x : ℝ ↦ (|a| + 2) + -(9 / 128) * x ^ 2) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (h1.const_mul_atTop_of_neg (by norm_num))
  have h3 := h1.atTop_mul_atBot₀ h2
  refine tendsto_atBot_mono' _ ?_ h3
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hq := quadratic_le_exp_of_nonneg (x := 3 * x ^ 2 / 8) (by positivity)
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have ha : a * x ^ 2 ≤ |a| * x ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg x)
  nlinarith [sq_nonneg x]

theorem tendsto_truncation_error {ρ : ℝ} (hρ1 : -1 < ρ) {b : ℕ → ℝ}
    (hb : ∀ k : ℕ, 2 ≤ k → gaussianTail (b k) = 1 / k) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * √(1 - ρ ^ 2) * exp (-(ρ / (1 + ρ) * b k ^ 2)) *
      (2 * (1 - gaussianTail (b k / 2)) ^ k)) atTop (𝓝 0) := by
  have hbt := tendsto_threshold hb
  have hσ : 0 ≤ √(1 - ρ ^ 2) := Real.sqrt_nonneg _
  set C : ℝ := 4 * π * √(1 - ρ ^ 2) with hC
  have hlim := (tendsto_exp_sq_sub_exp (a := 1 / (1 + ρ))).comp hbt
  have hlim2 := hlim.const_mul C
  rw [mul_zero] at hlim2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2 ?_ ?_
  · exact Eventually.of_forall fun k ↦ mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) (pow_nonneg (by linarith [gaussianTail_le_one (b k / 2)]) _))
  · filter_upwards [eventually_ge_atTop 2, hbt.eventually_ge_atTop 1] with k hk hb1
    have hb0 : 0 < b k := by linarith
    have hT := hb k hk
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hφ := phi_pos (b k)
    have hk1 : (k : ℝ) ≤ (1 + b k) / phi (b k) := by
      have h := phi_le_mul_gaussianTail hb0.le
      rw [hT] at h
      rw [le_div_iff₀ hφ]
      have : phi (b k) * k ≤ (1 + b k) * (1 / k) * k := mul_le_mul_of_nonneg_right h (by linarith)
      have e : (1 + b k) * (1 / k) * k = 1 + b k := by field_simp
      linarith
    have hhalf : exp (3 * b k ^ 2 / 8) ≤ (k : ℝ) * gaussianTail (b k / 2) := by
      have h := le_gaussianTail_add (x := b k) (y := -(b k / 2)) (by linarith)
      rw [hT, show b k + -(b k / 2) = b k / 2 by ring] at h
      have h2 := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ k by linarith)
      have e : exp (-(b k * -(b k / 2)) - (-(b k / 2)) ^ 2 / 2) * (1 / k) * k =
          exp (3 * b k ^ 2 / 8) := by
        field_simp
        congr 1
        ring
      rw [e] at h2
      linarith
    have hpow : (1 - gaussianTail (b k / 2)) ^ k ≤ exp (-(exp (3 * b k ^ 2 / 8))) := by
      have h := pow_le_pow_left₀ (by linarith [gaussianTail_le_one (b k / 2)])
        (one_sub_le_exp_neg (gaussianTail (b k / 2))) k
      rw [← exp_nat_mul] at h
      exact h.trans (exp_le_exp.2 (by linarith))
    have h1ρ : 1 + ρ ≠ 0 := by linarith
    have hinv : (1 + b k) / phi (b k) = (1 + b k) * (√(2 * π) * exp (b k ^ 2 / 2)) := by
      rw [phi, div_eq_mul_inv, mul_inv, inv_inv, ← exp_neg, neg_div, neg_neg]
    have hkb : (k : ℝ) ≤ exp (b k) * (√(2 * π) * exp (b k ^ 2 / 2)) := by
      rw [hinv] at hk1
      exact hk1.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (b k)])
        (by positivity))
    have hk2 : (k : ℝ) ^ 2 ≤ 2 * π * exp (b k ^ 2 + 2 * b k) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg k) hkb 2
      have e : (exp (b k) * (√(2 * π) * exp (b k ^ 2 / 2))) ^ 2 =
          2 * π * exp (b k ^ 2 + 2 * b k) := by
        rw [show b k ^ 2 + 2 * b k = (b k ^ 2 / 2 + b k) + (b k ^ 2 / 2 + b k) by ring, exp_add,
          show (exp (b k) * (√(2 * π) * exp (b k ^ 2 / 2))) ^ 2 =
            √(2 * π) ^ 2 * (exp (b k ^ 2 / 2) * exp (b k)) * (exp (b k ^ 2 / 2) * exp (b k)) by
              ring, Real.sq_sqrt (by positivity), ← exp_add]
        ring
      rw [e] at h
      exact h
    have hP0 : 0 ≤ (1 - gaussianTail (b k / 2)) ^ k :=
      pow_nonneg (by linarith [gaussianTail_le_one (b k / 2)]) _
    calc (k : ℝ) ^ 2 * √(1 - ρ ^ 2) * exp (-(ρ / (1 + ρ) * b k ^ 2)) *
          (2 * (1 - gaussianTail (b k / 2)) ^ k) ≤
        2 * π * exp (b k ^ 2 + 2 * b k) * √(1 - ρ ^ 2) * exp (-(ρ / (1 + ρ) * b k ^ 2)) *
          (2 * exp (-(exp (3 * b k ^ 2 / 8)))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk2 hσ)
            (exp_pos _).le) (mul_le_mul_of_nonneg_left hpow (by norm_num))
            (mul_nonneg (by norm_num) hP0) (by positivity)
      _ = C * exp (1 / (1 + ρ) * b k ^ 2 + 2 * b k - exp (3 * b k ^ 2 / 8)) := by
          have e : exp (b k ^ 2 + 2 * b k) * exp (-(ρ / (1 + ρ) * b k ^ 2)) *
              exp (-(exp (3 * b k ^ 2 / 8))) =
                exp (1 / (1 + ρ) * b k ^ 2 + 2 * b k - exp (3 * b k ^ 2 / 8)) := by
            rw [← exp_add, ← exp_add]
            congr 1
            field_simp
            ring
          rw [hC, ← e]
          ring

theorem tendsto_simplexConstant_ratio {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) {b : ℕ → ℝ}
    (hb : ∀ k : ℕ, 2 ≤ k → gaussianTail (b k) = 1 / k) :
    Tendsto (fun k : ℕ ↦ Gamma (1 / (1 + ρ)) ^ 2 * exp (ρ / (1 + ρ) * b k ^ 2) /
      (√(1 - ρ ^ 2) * k) / simplexConstant ρ k) atTop (𝓝 1) := by
  have hbt := tendsto_threshold hb
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hG : 0 < Gamma (1 / (1 + ρ)) := Gamma_pos_of_pos (by
    have : 0 < 1 + ρ := by linarith
    positivity)
  have hlim := ((tendsto_sq_sub_neg_log_gaussianTail.comp hbt).const_mul (ρ / (1 + ρ))).rexp
  rw [mul_zero, exp_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hL : 0 < log (k : ℝ) := log_pos (by linarith)
  have hΦ : -log (gaussianTail (b k)) = log (k : ℝ) := by
    rw [hb k hk, one_div, log_inv, neg_neg]
  have h4 : (0 : ℝ) < 4 * π * log k := by positivity
  simp only [Function.comp_apply]
  rw [hΦ]
  symm
  calc Gamma (1 / (1 + ρ)) ^ 2 * exp (ρ / (1 + ρ) * b k ^ 2) / (√(1 - ρ ^ 2) * k) /
        simplexConstant ρ k =
      exp (ρ / (1 + ρ) * b k ^ 2) * (k : ℝ)⁻¹ * (exp (log k * (-(1 - ρ) / (1 + ρ))))⁻¹ *
        (exp ((log (4 * π) + log (log k)) * (-ρ / (1 + ρ))))⁻¹ := by
        rw [simplexConstant, rpow_def_of_pos hk0, rpow_def_of_pos h4,
          log_mul (by positivity) hL.ne']
        field_simp
    _ = exp (ρ / (1 + ρ) * b k ^ 2 + -log k + -(log k * (-(1 - ρ) / (1 + ρ))) +
          -((log (4 * π) + log (log k)) * (-ρ / (1 + ρ)))) := by
        rw [exp_add, exp_add, exp_add, exp_neg, exp_neg, exp_neg, exp_log hk0]
    _ = exp (ρ / (1 + ρ) * (b k ^ 2 - 2 * log k + log (log k) + log (4 * π))) := by
        congr 1
        field_simp
        ring

theorem abs_sum_noiseStability_simplexCell_sub_le :
    ∀ ρ : ℝ, -1 < ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k d : ℕ, k₀ ≤ k → k ≤ d + 1 →
      (∃ v : Fin k → EuclideanSpace ℝ (Fin d), IsRegularSimplex v) ∧
      ∀ v : Fin k → EuclideanSpace ℝ (Fin d), IsRegularSimplex v →
        |∑ i, noiseStability ρ (simplexCell v i) - simplexConstant ρ k| ≤
          ε * simplexConstant ρ k := by
  intro ρ hρ1 hρ2 ε hε
  have hρ : ρ ^ 2 < 1 := by nlinarith
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h1ρ : 0 < 1 + ρ := by linarith
  have hG : 0 < Gamma (1 / (1 + ρ)) := Gamma_pos_of_pos (by positivity)
  have hex : ∀ k : ℕ, ∃ x : ℝ, 2 ≤ k → gaussianTail x = 1 / k := fun k ↦ by
    by_cases hk : 2 ≤ k
    · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨x, -, hx⟩ := exists_gaussianTail_eq (q := 1 / k) (by positivity) (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith)
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose b hb using hex
  have hbt := tendsto_threshold hb
  have hA := tendsto_integral_integrand hρ1 hρ2 hb
  have hA' : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * √(1 - ρ ^ 2) * exp (-(ρ / (1 + ρ) * b k ^ 2)) *
      ∫ g, ∫ h, (Ici (b k / 2)).indicator (1 : ℝ → ℝ) g *
        ((Ici (b k / 2)).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h) *
          bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ (k - 1))
        ∂gaussianReal 0 1 ∂gaussianReal 0 1) atTop (𝓝 (Gamma (1 / (1 + ρ)) ^ 2)) := by
    refine hA.congr' ?_
    filter_upwards [hbt.eventually_gt_atTop 0] with k hk
    exact (mul_integral_restricted_eq hρ1 hρ2 hk k (k - 1)).symm
  have hE : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * √(1 - ρ ^ 2) * exp (-(ρ / (1 + ρ) * b k ^ 2)) *
      (∫ g, ∫ h, bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ (k - 1)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 -
      ∫ g, ∫ h, (Ici (b k / 2)).indicator (1 : ℝ → ℝ) g *
        ((Ici (b k / 2)).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h) *
          bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ (k - 1))
        ∂gaussianReal 0 1 ∂gaussianReal 0 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_truncation_error hρ1 hb) ?_ ?_
    · refine Eventually.of_forall fun k ↦ mul_nonneg (by positivity) ?_
      exact (integral_sub_integral_restricted_bounds hρ1 hρ2 (b k / 2) (k - 1)).1
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have h := (integral_sub_integral_restricted_bounds hρ1 hρ2 (b k / 2) (k - 1)).2
      rw [Nat.sub_add_cancel hk] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
  have hT := hA'.add hE
  rw [add_zero] at hT
  have hR := tendsto_simplexConstant_ratio hρ1 hρ2 hb
  have hq := (hT.mul hR).div_const (Gamma (1 / (1 + ρ)) ^ 2)
  rw [mul_one, div_self (by positivity)] at hq
  have hq' : Tendsto (fun k : ℕ ↦ (k : ℝ) * (∫ g, ∫ h,
      bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ (k - 1)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1) / simplexConstant ρ k) atTop (𝓝 1) := by
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [exp_neg]
    field_simp
    ring
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hq'.eventually (Icc_mem_nhds
    (show 1 - ε < 1 by linarith) (show (1 : ℝ) < 1 + ε by linarith)))
  refine ⟨max k₀ 2, fun k d hk hkd ↦ ⟨exists_isRegularSimplex (le_of_max_le_right hk) hkd,
    fun v hv ↦ ?_⟩⟩
  have hk2 : 2 ≤ k := le_of_max_le_right hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [sum_noiseStability_simplexCell hρ hv]
  have h := hk₀ (n + 1) (le_of_max_le_left hk)
  have hkr : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk2
  have hc : 0 < simplexConstant ρ (n + 1) := by
    unfold simplexConstant
    have hL : 0 < log ((n + 1 : ℕ) : ℝ) := log_pos (by linarith)
    have h1 := rpow_pos_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by linarith)
      (-(1 - ρ) / (1 + ρ))
    have h2 := rpow_pos_of_pos (show (0 : ℝ) < 4 * π * log ((n + 1 : ℕ) : ℝ) by positivity)
      (-ρ / (1 + ρ))
    positivity
  simp only [Nat.add_sub_cancel] at h
  rw [le_div_iff₀ hc, div_le_iff₀ hc] at h
  rw [abs_le]
  push_cast at h ⊢
  constructor <;> nlinarith [h.1, h.2]

end B0124
