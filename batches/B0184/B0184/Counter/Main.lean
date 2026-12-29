module

public import B0184.Counter.Single
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

def doubleEquiv (k : ℕ) (A : Type) : (Fin (2 * k) → A) ≃ (Fin 2 → Fin k → A) where
  toFun x i l := x (finProdFinEquiv (i, l))
  invFun w m := w (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2
  left_inv x := by
    funext m
    show x (finProdFinEquiv ((finProdFinEquiv.symm m).1, (finProdFinEquiv.symm m).2)) = x m
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv w := by
    funext i l
    show w (finProdFinEquiv.symm (finProdFinEquiv (i, l))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, l))).2 = w i l
    rw [Equiv.symm_apply_apply]

theorem power_double {A B : Type} (P : Table A B) (k : ℕ)
    (z : (Fin 2 → Fin k → A) × (Fin 2 → Fin k → B)) :
    power (power P k) 2 z =
      power P (2 * k) ((doubleEquiv k A).symm z.1, (doubleEquiv k B).symm z.2) := by
  simp only [power]
  rw [← Fintype.prod_prod_type']
  refine Fintype.prod_equiv finProdFinEquiv _ _ fun p => ?_
  show P (z.1 p.1 p.2, z.2 p.1 p.2) = P (z.1 (finProdFinEquiv.symm (finProdFinEquiv p)).1
    (finProdFinEquiv.symm (finProdFinEquiv p)).2, z.2 (finProdFinEquiv.symm (finProdFinEquiv p)).1
    (finProdFinEquiv.symm (finProdFinEquiv p)).2)
  rw [Equiv.symm_apply_apply]

theorem T_power_double {A B : Type} (P : Table A B) (k : ℕ) :
    T (power (power P k) 2) = T (power P (2 * k)) :=
  T_congr (doubleEquiv k A) (doubleEquiv k B) (power_double P k)

theorem binEntropy_le {t : ℝ} (h1 : t < 1) :
    binEntropy t ≤ t * log (1 / t) + t := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  have h2 : 0 < 1 - t := by linarith
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - t) by positivity)
  rw [one_div, Real.log_inv] at h3
  have h4 : (1 - t) * (-log (1 - t)) ≤ t := by
    have := mul_le_mul_of_nonneg_left h3 h2.le
    rw [show (1 - t) * ((1 - t)⁻¹ - 1) = t by field_simp; ring] at this
    exact this
  rw [one_div, Real.log_inv]
  nlinarith

theorem exp_seven_gt : (285 : ℝ) < exp 7 := by
  have h := Real.exp_one_gt_d9
  have : exp 7 = exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (285 : ℝ) < 2.7182818283 ^ 7 := by norm_num
    _ < exp 1 ^ 7 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)

theorem finite_counterexample : Statements.FiniteCounterexample := by
  unfold Statements.FiniteCounterexample
  intro n ε
  have hn0 : n = 2 ^ 400 := rfl
  have hε : ε = 1 / (400 * (n : ℝ)) := rfl
  clear_value n ε
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 2 ^ 400 := ⟨_, rfl⟩
  have hn : (n : ℝ) = X := by rw [hXdef, hn0, Nat.cast_pow, Nat.cast_ofNat]
  have hX1 : (1 : ℝ) ≤ X := by rw [hXdef]; exact one_le_pow₀ (by norm_num)
  have hlogX : log X = 400 * log 2 := by rw [hXdef, Real.log_pow]; norm_num
  clear hXdef
  have hnpos : (0 : ℝ) < n := by rw [hn]; linarith
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact hX1
  have h0 : 0 < ε := by rw [hε]; positivity
  have hnε : (n : ℝ) * ε = 1 / 400 := by rw [hε]; field_simp
  have h1 : ε < 1 := by
    rw [hε, div_lt_one (by linarith)]
    linarith
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hV1 : erasureDeficit ε 1 < 20 * ε := by
    have hb := erasure_single_bound h0 h1
    have hL : logScale ε ≤ 409 * log 2 := by
      unfold logScale
      rw [hε, one_div_one_div, Real.log_mul (by norm_num) hnpos.ne', hn, hlogX]
      have : log (400 : ℝ) ≤ 9 * log 2 := by
        calc log (400 : ℝ) ≤ log ((2 : ℝ) ^ 9) := Real.log_le_log (by norm_num) (by norm_num)
          _ = 9 * log 2 := by rw [Real.log_pow]; norm_num
      linarith
    have hL0 : 0 ≤ logScale ε := by
      unfold logScale
      exact Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
    have hlog7 : log (1 + logScale ε) < 7 := by
      rw [Real.log_lt_iff_lt_exp (by linarith)]
      have := exp_seven_gt
      linarith
    have := mul_lt_mul_of_pos_left hlog7 h0
    linarith
  have hm : 0 < n := by rw [hn0]; positivity
  obtain ⟨g, hg⟩ := exists_sphereLists (m := n) (s := 20) (b := 2 ^ 20) hm (by norm_num)
    (by positivity) (by rw [hn0, ← pow_mul])
  have hD : 185 * log 2 ≤ g.deficit := by
    have hlogn : log (n : ℝ) = 400 * log 2 := by rw [hn, hlogX]
    have hc : (((2 ^ 20 : ℕ) : ℝ)) = (2 : ℝ) ^ 20 := by norm_num
    have hlogb : log (((2 ^ 20 : ℕ) : ℝ)) = 20 * log 2 := by
      rw [hc, Real.log_pow]; norm_num
    have hlogs : log (((20 : ℕ) : ℝ) * ((2 ^ 20 : ℕ) : ℝ) ^ 2 + 1) ≤ 45 * log 2 := by
      have hY : (1 : ℝ) ≤ 2 ^ 40 := one_le_pow₀ (by norm_num)
      calc log (((20 : ℕ) : ℝ) * ((2 ^ 20 : ℕ) : ℝ) ^ 2 + 1) ≤ log ((2 : ℝ) ^ 45) := by
            refine Real.log_le_log (by positivity) ?_
            rw [hc, ← pow_mul, show (45 : ℕ) = 5 + 40 from rfl, pow_add]
            norm_num
        _ = 45 * log 2 := by rw [Real.log_pow]; norm_num
    rw [hlogn, hlogb] at hg
    have h20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
    rw [h20] at hg hlogs
    linarith
  have hblock := oneErasure_bound g ε h0 h1 hm
  set b₁ := oneErasureProb ε n with hb₁
  have hpow1 : (1 - ε) ^ (n - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hpow2 : 1 - ((n - 1 : ℕ) : ℝ) * ε ≤ (1 - ε) ^ (n - 1) := by
    have := one_add_le_pow_of_two_add_nonneg (a := -ε) (by linarith) (n - 1)
    rw [show (1 : ℝ) + -ε = 1 - ε by ring] at this
    linarith
  have hcast : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hb₁eq : b₁ = (1 / 400) * (1 - ε) ^ (n - 1) := by
    rw [hb₁, oneErasureProb, hnε.symm]
  have hb₁lo : 399 / 160000 ≤ b₁ := by
    rw [hb₁eq]
    have : (1 : ℝ) - (n : ℝ) * ε ≤ 1 - ((n - 1 : ℕ) : ℝ) * ε := by nlinarith
    rw [hnε] at this
    nlinarith
  have hb₁hi : b₁ ≤ 1 / 400 := by
    rw [hb₁eq]
    nlinarith
  have hb₁pos : 0 < b₁ := lt_of_lt_of_le (by norm_num) hb₁lo
  have hb₁lt : b₁ < 1 := by linarith
  have hh := binEntropy_le hb₁lt
  have hlogb : log (1 / b₁) ≤ 9 * log 2 := by
    have hinv : 1 / b₁ ≤ (2 : ℝ) ^ 9 := by
      rw [div_le_iff₀ hb₁pos]
      have h9 : (2 : ℝ) ^ 9 = 512 := by norm_num
      rw [h9]
      linarith
    calc log (1 / b₁) ≤ log ((2 : ℝ) ^ 9) := Real.log_le_log (by positivity) hinv
      _ = 9 * log 2 := by rw [Real.log_pow]; norm_num
  have hVn : 100 * ε < erasureDeficit ε n := by
    have key : b₁ * (g.deficit - 4 * log 2) - 2 * binEntropy b₁ ≥ b₁ * (163 * log 2 - 2) := by
      have : b₁ * log (1 / b₁) ≤ b₁ * (9 * log 2) := mul_le_mul_of_nonneg_left hlogb hb₁pos.le
      have := mul_le_mul_of_nonneg_left hD hb₁pos.le
      linarith
    have hq : 110 ≤ 163 * log 2 - 2 := by linarith
    have hpos : b₁ * (163 * log 2 - 2) > 1 / 4 := by
      have := mul_le_mul hb₁lo hq (by norm_num) hb₁pos.le
      linarith
    have : (n : ℝ) * erasureDeficit ε n > 1 / 4 := by linarith
    have h100 : (n : ℝ) * (100 * ε) = 1 / 4 := by rw [mul_left_comm, hnε]; norm_num
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc hnpos.le
    linarith
  have hT : T (power (erasure ε) n) < (n : ℝ) * T (erasure ε) := by
    have e1 : erasureDeficit ε n = M (erasure ε) - T (power (erasure ε) n) / n := rfl
    have e2 : erasureDeficit ε 1 = M (erasure ε) - T (erasure ε) := by
      show M (erasure ε) - T (power (erasure ε) 1) / ((1 : ℕ) : ℝ) = _
      rw [T_power_one, Nat.cast_one, div_one]
    have : T (power (erasure ε) n) / n < T (erasure ε) := by linarith
    rwa [div_lt_iff₀ hnpos, mul_comm] at this
  refine ⟨hVn, hV1, hT, ?_⟩
  by_contra hcon
  push Not at hcon
  have hind : ∀ j, j ≤ 400 → (2 : ℝ) ^ j * T (erasure ε) ≤ T (power (erasure ε) (2 ^ j)) := by
    intro j
    induction j with
    | zero => intro _; simp [T_power_one]
    | succ j ih =>
      intro hj
      have h := hcon j (by omega)
      rw [T_power_double, ← pow_succ'] at h
      have := ih (by omega)
      rw [pow_succ']
      linarith
  have := hind 400 le_rfl
  have hpow : ((2 : ℝ) ^ 400) = n := by rw [hn0, Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow, ← hn0] at this
  linarith

end B0184
