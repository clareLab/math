module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

namespace B0142

open Real Finset

def rademacher (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem rademacher_true : rademacher true = 1 := rfl

@[simp] theorem rademacher_false : rademacher false = -1 := rfl

theorem rademacher_mul_self (b : Bool) : rademacher b * rademacher b = 1 := by
  cases b <;> norm_num

theorem rademacher_not (b : Bool) : rademacher (!b) = -rademacher b := by
  cases b <;> norm_num

theorem exp_half_lt : exp (1 / 2) < 5 / 3 := by
  have h1 : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  nlinarith

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem card_fun_bool_pos : (0 : ℝ) < Fintype.card (κ → Bool) := by
  exact_mod_cast Fintype.card_pos

theorem sum_eq_zero_of_flip (p : κ) {F : (κ → Bool) → ℝ}
    (h : ∀ ε, F (Function.update ε p (!ε p)) = -F ε) : ∑ ε, F ε = 0 := by
  let e : (κ → Bool) ≃ (κ → Bool) :=
    { toFun := fun ε ↦ Function.update ε p (!ε p)
      invFun := fun ε ↦ Function.update ε p (!ε p)
      left_inv := fun ε ↦ by simp
      right_inv := fun ε ↦ by simp }
  have h1 : ∑ ε, F (e ε) = ∑ ε, F ε := Equiv.sum_comp e F
  have h2 : ∑ ε, F (e ε) = -∑ ε, F ε := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ε _ ↦ h ε
  linarith

theorem sum_mul_sum_rademacher {F : (κ → Bool) → ℝ} (u v : κ → ℝ)
    (hF : ∀ p, u p ≠ 0 → ∀ ε, F (Function.update ε p (!ε p)) = F ε) :
    ∑ ε, F ε * ((∑ p, rademacher (ε p) * u p) * (∑ p, rademacher (ε p) * v p)) =
      (∑ ε, F ε) * ∑ p, u p * v p := by
  have e1 : ∀ ε, F ε * ((∑ p, rademacher (ε p) * u p) * (∑ p, rademacher (ε p) * v p)) =
      ∑ p, ∑ q, u p * v q * (F ε * (rademacher (ε p) * rademacher (ε q))) := fun ε ↦ by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  simp_rw [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single p]
  · simp_rw [rademacher_mul_self, mul_one]
    rw [← Finset.mul_sum]
    ring
  · intro q _ hqp
    by_cases hu : u p = 0
    · simp [hu]
    have hz : ∑ ε, F ε * (rademacher (ε p) * rademacher (ε q)) = 0 :=
      sum_eq_zero_of_flip p fun ε ↦ by
        simp only [Function.update_self, rademacher_not, Function.update_of_ne hqp, hF p hu ε]
        ring
    rw [← Finset.mul_sum, hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ p) h

theorem sum_exp_rademacher_le (u : κ → ℝ) :
    ∑ ε : κ → Bool, exp (∑ p, rademacher (ε p) * u p) ≤
      (Fintype.card (κ → Bool) : ℝ) * exp ((∑ p, u p ^ 2) / 2) := by
  have e1 : ∀ ε : κ → Bool, exp (∑ p, rademacher (ε p) * u p) =
      ∏ p, exp (rademacher (ε p) * u p) := fun ε ↦ by
    rw [Real.exp_sum]
  simp_rw [e1]
  rw [show (∑ ε : κ → Bool, ∏ p, exp (rademacher (ε p) * u p)) =
      ∏ p, ∑ b : Bool, exp (rademacher b * u p) from
    (Fintype.prod_sum (fun p (b : Bool) ↦ exp (rademacher b * u p))).symm]
  have e2 : ∀ p, ∑ b : Bool, exp (rademacher b * u p) = 2 * cosh (u p) := fun p ↦ by
    rw [Fintype.sum_bool, Real.cosh_eq, rademacher_true, rademacher_false, one_mul, neg_one_mul]
    ring
  simp_rw [e2]
  calc ∏ p, 2 * cosh (u p) ≤ ∏ p, 2 * exp (u p ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun p _ ↦ (mul_pos two_pos (cosh_pos _)).le) fun p _ ↦
          mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (by norm_num)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      have e3 : ∑ p, u p ^ 2 / 2 = (∑ p, u p ^ 2) / 2 := by
        rw [eq_div_iff two_ne_zero, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [e3]

theorem sum_exp_neg_rademacher_le (u : κ → ℝ) :
    ∑ ε : κ → Bool, exp (-∑ p, rademacher (ε p) * u p) ≤
      (Fintype.card (κ → Bool) : ℝ) * exp ((∑ p, u p ^ 2) / 2) := by
  have h := sum_exp_rademacher_le (fun p ↦ -u p)
  have e : ∀ ε : κ → Bool, ∑ p, rademacher (ε p) * -u p = -∑ p, rademacher (ε p) * u p :=
    fun ε ↦ by rw [← Finset.sum_neg_distrib]; simp_rw [mul_neg]
  simp_rw [e, neg_sq] at h
  exact h

theorem sum_exp_rademacher_add_le (u : κ → ℝ) (lam : ℝ) :
    ∑ ε : κ → Bool, (exp (lam * ∑ p, rademacher (ε p) * u p) +
      exp (-(lam * ∑ p, rademacher (ε p) * u p))) ≤
      (Fintype.card (κ → Bool) : ℝ) * (2 * exp (lam ^ 2 * (∑ p, u p ^ 2) / 2)) := by
  have e : ∀ ε : κ → Bool, lam * ∑ p, rademacher (ε p) * u p =
      ∑ p, rademacher (ε p) * (lam * u p) := fun ε ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have e2 : ∑ p, (lam * u p) ^ 2 = lam ^ 2 * ∑ p, u p ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  have h1 := sum_exp_rademacher_le (fun p ↦ lam * u p)
  have h2 := sum_exp_neg_rademacher_le (fun p ↦ lam * u p)
  rw [e2] at h1 h2
  linarith

theorem sum_pow_four_rademacher_le (u : κ → ℝ) :
    ∑ ε : κ → Bool, (∑ p, rademacher (ε p) * u p) ^ 4 ≤
      (Fintype.card (κ → Bool) : ℝ) * (80 * (∑ p, u p ^ 2) ^ 2) := by
  set σ := ∑ p, u p ^ 2 with hσ
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun p _ ↦ sq_nonneg (u p)
  rcases hσ0.eq_or_lt with h0 | h0
  · have hu : ∀ p, u p = 0 := fun p ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ sq_nonneg (u p))).1 h0.symm p
        (Finset.mem_univ p)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [← h0]
    simp [hu]
  set c := 1 / √σ with hc
  have hc2 : c ^ 2 * σ = 1 := by
    rw [hc, div_pow, Real.sq_sqrt hσ0, one_pow, one_div_mul_cancel h0.ne']
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have key : ∀ t : ℝ, t ^ 4 ≤ 24 * σ ^ 2 * (exp (c * t) + exp (-(c * t))) := fun t ↦ by
    have h4 := Real.pow_div_factorial_le_exp _ (abs_nonneg (c * t)) 4
    have hf : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hf] at h4
    have hy : exp |c * t| ≤ exp (c * t) + exp (-(c * t)) := by
      rcases abs_cases (c * t) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [Real.exp_pos (-(c * t))]
      · rw [h]; linarith [Real.exp_pos (c * t)]
    have ha : |c * t| ^ 4 = (c * t) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    have ht : t ^ 4 = σ ^ 2 * |c * t| ^ 4 := by
      rw [ha, mul_pow, show σ ^ 2 * (c ^ 4 * t ^ 4) = (c ^ 2 * σ) ^ 2 * t ^ 4 by ring, hc2]
      ring
    have h5 : |c * t| ^ 4 ≤ 24 * (exp (c * t) + exp (-(c * t))) := by linarith
    rw [ht]
    calc σ ^ 2 * |c * t| ^ 4 ≤ σ ^ 2 * (24 * (exp (c * t) + exp (-(c * t)))) :=
          mul_le_mul_of_nonneg_left h5 hσ2
      _ = 24 * σ ^ 2 * (exp (c * t) + exp (-(c * t))) := by ring
  have hb := sum_exp_rademacher_add_le u c
  rw [← hσ, hc2] at hb
  have hcard := (card_fun_bool_pos (κ := κ)).le
  have he := exp_half_lt
  calc ∑ ε : κ → Bool, (∑ p, rademacher (ε p) * u p) ^ 4 ≤
        ∑ ε : κ → Bool, 24 * σ ^ 2 * (exp (c * ∑ p, rademacher (ε p) * u p) +
          exp (-(c * ∑ p, rademacher (ε p) * u p))) :=
        Finset.sum_le_sum fun ε _ ↦ key _
    _ = 24 * σ ^ 2 * ∑ ε : κ → Bool, (exp (c * ∑ p, rademacher (ε p) * u p) +
          exp (-(c * ∑ p, rademacher (ε p) * u p))) := by rw [Finset.mul_sum]
    _ ≤ 24 * σ ^ 2 * ((Fintype.card (κ → Bool) : ℝ) * (2 * exp (1 / 2))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (Fintype.card (κ → Bool) : ℝ) * (σ ^ 2 * (48 * exp (1 / 2))) := by ring
    _ ≤ (Fintype.card (κ → Bool) : ℝ) * (σ ^ 2 * 80) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hσ2) hcard
    _ = (Fintype.card (κ → Bool) : ℝ) * (80 * σ ^ 2) := by ring

theorem sum_indicator_rademacher_le (u : κ → ℝ) (hu : ∑ p, u p ^ 2 ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    ∑ ε : κ → Bool, (if r < |∑ p, rademacher (ε p) * u p| then (1 : ℝ) else 0) ≤
      (Fintype.card (κ → Bool) : ℝ) * (2 * exp (-(r ^ 2 / 2))) := by
  have key : ∀ t : ℝ, (if r < |t| then (1 : ℝ) else 0) ≤
      exp (-r ^ 2) * (exp (r * t) + exp (-(r * t))) := fun t ↦ by
    split_ifs with h
    · have h1 : r ^ 2 ≤ r * |t| := by nlinarith
      have h2 : exp (r * |t|) ≤ exp (r * t) + exp (-(r * t)) := by
        rcases abs_cases t with ⟨h3, _⟩ | ⟨h3, _⟩
        · rw [h3]; linarith [Real.exp_pos (-(r * t))]
        · rw [h3, mul_neg]; linarith [Real.exp_pos (r * t)]
      have h4 : 1 ≤ exp (-r ^ 2) * exp (r * |t|) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc (1 : ℝ) ≤ exp (-r ^ 2) * exp (r * |t|) := h4
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    · positivity
  have hb := sum_exp_rademacher_add_le u r
  have hcard := (card_fun_bool_pos (κ := κ)).le
  calc ∑ ε : κ → Bool, (if r < |∑ p, rademacher (ε p) * u p| then (1 : ℝ) else 0) ≤
        ∑ ε : κ → Bool, exp (-r ^ 2) * (exp (r * ∑ p, rademacher (ε p) * u p) +
          exp (-(r * ∑ p, rademacher (ε p) * u p))) := Finset.sum_le_sum fun ε _ ↦ key _
    _ = exp (-r ^ 2) * ∑ ε : κ → Bool, (exp (r * ∑ p, rademacher (ε p) * u p) +
          exp (-(r * ∑ p, rademacher (ε p) * u p))) := by rw [Finset.mul_sum]
    _ ≤ exp (-r ^ 2) * ((Fintype.card (κ → Bool) : ℝ) * (2 * exp (r ^ 2 * 1 / 2))) := by
      refine mul_le_mul_of_nonneg_left (hb.trans ?_) (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by norm_num)) hcard
      have := mul_le_mul_of_nonneg_left hu (sq_nonneg r)
      linarith
    _ = (Fintype.card (κ → Bool) : ℝ) * (2 * exp (-(r ^ 2 / 2))) := by
      rw [show exp (-(r ^ 2 / 2)) = exp (-r ^ 2) * exp (r ^ 2 * 1 / 2) by
        rw [← Real.exp_add]; congr 1; ring]
      ring

theorem sum_sq_sub_rademacher_le (u : κ → ℝ) (hu : ∑ p, u p ^ 2 ≤ 1) (r : ℝ) :
    ∑ ε : κ → Bool, max (|∑ p, rademacher (ε p) * u p| - r) 0 ^ 2 ≤
      (Fintype.card (κ → Bool) : ℝ) * (7 * exp (-r)) := by
  have key : ∀ t : ℝ, max (|t| - r) 0 ^ 2 ≤ 2 * exp (-r) * (exp (1 * t) + exp (-(1 * t))) :=
    fun t ↦ by
      have hpos : 0 ≤ 2 * exp (-r) * (exp (1 * t) + exp (-(1 * t))) := by positivity
      rcases le_total (|t| - r) 0 with h | h
      · rw [max_eq_right h, zero_pow two_ne_zero]
        exact hpos
      · rw [max_eq_left h]
        have h2 := Real.pow_div_factorial_le_exp _ h 2
        have hf : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [hf] at h2
        have h6 : exp |t| ≤ exp (1 * t) + exp (-(1 * t)) := by
          rcases abs_cases t with ⟨h3, _⟩ | ⟨h3, _⟩
          · rw [h3, one_mul]; linarith [Real.exp_pos (-t)]
          · rw [h3, one_mul]; linarith [Real.exp_pos t]
        have h7 : exp (|t| - r) = exp (-r) * exp |t| := by
          rw [← Real.exp_add]; congr 1; ring
        have h8 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-r)).le
        rw [h7] at h2
        linarith
  have hb := sum_exp_rademacher_add_le u 1
  have hcard := (card_fun_bool_pos (κ := κ)).le
  have he := exp_half_lt
  have hr := Real.exp_pos (-r)
  calc ∑ ε : κ → Bool, max (|∑ p, rademacher (ε p) * u p| - r) 0 ^ 2 ≤
        ∑ ε : κ → Bool, 2 * exp (-r) * (exp (1 * ∑ p, rademacher (ε p) * u p) +
          exp (-(1 * ∑ p, rademacher (ε p) * u p))) := Finset.sum_le_sum fun ε _ ↦ key _
    _ = 2 * exp (-r) * ∑ ε : κ → Bool, (exp (1 * ∑ p, rademacher (ε p) * u p) +
          exp (-(1 * ∑ p, rademacher (ε p) * u p))) := by rw [Finset.mul_sum]
    _ ≤ 2 * exp (-r) * ((Fintype.card (κ → Bool) : ℝ) * (2 * exp (1 / 2))) := by
      refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by norm_num)) hcard
      linarith
    _ = (Fintype.card (κ → Bool) : ℝ) * (exp (-r) * (4 * exp (1 / 2))) := by ring
    _ ≤ (Fintype.card (κ → Bool) : ℝ) * (exp (-r) * 7) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hr.le) hcard
    _ = (Fintype.card (κ → Bool) : ℝ) * (7 * exp (-r)) := by ring

end B0142
