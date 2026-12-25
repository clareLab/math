module

public import SelbergOrthogonality.GlobalLog

@[expose] public section

noncomputable section
open Real Filter Metric Finset
namespace Selberg

theorem LogBound.neg {p : ℕ} {θ C : ℝ} {b : ℕ → ℂ} (h : LogBound p θ C b) :
    LogBound p θ C (fun j => -b j) :=
  ⟨h.prime, h.exponent, h.positive, fun j hj => by rw [norm_neg]; exact h.bound j hj⟩

theorem localLog_neg (b : ℕ → ℂ) (z : ℂ) :
    localLog (fun j => -b j) z = -localLog b z := by
  simp [localLog, neg_mul, tsum_neg]

theorem LogBound.coefficient_sq {p : ℕ} {θ C : ℝ} {b : ℕ → ℂ} (h : LogBound p θ C b) (j : ℕ) :
    ‖logCoeff b j‖ ^ 2 ≤
      exp (C * ((2 : ℝ) ^ (θ - 1 / 2) / (1 - (2 : ℝ) ^ (θ - 1 / 2)))) ^ 2 * (p : ℝ) ^ j := by
  have hp : 1 < (p : ℝ) := Nat.one_lt_cast.mpr h.prime.one_lt
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans hp
  set q := (2 : ℝ) ^ (θ - 1 / 2) with hq
  set K := exp (C * (q / (1 - q)))
  have hq₀ : 0 < q := rpow_pos_of_pos two_pos _
  have hq₁ : q < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [h.exponent])
  set R := (p : ℝ) ^ (-(1 / 2 : ℝ))
  have hR : 0 < R := rpow_pos_of_pos hp₀ _
  have hpR : (p : ℝ) ^ θ * R ≤ q := by
    rw [← rpow_add hp₀, show θ + -(1 / 2 : ℝ) = θ - 1 / 2 by ring]
    exact rpow_le_rpow_of_nonpos two_pos (by exact_mod_cast h.prime.two_le)
      (by linarith [h.exponent])
  obtain ⟨ρ, M, hρ, hd, -⟩ := log_radius h.prime h.exponent h.positive h.bound
  have hu : DiffContOnCl ℂ (logFactor b) (ball 0 R) :=
    hd.cexp.diffContOnCl_ball (closedBall_subset_ball hρ)
  have hs : HasSum (fun i : ℕ => C * q ^ (i + 1)) (C * (q / (1 - q))) := by
    convert (hasSum_geometric_of_lt_one hq₀.le hq₁).mul_left (C * q) using 1
    · funext i
      ring
    · field_simp
  have hb : ∀ z ∈ sphere (0 : ℂ) R, ‖logFactor b z‖ ≤ K := by
    intro z hz
    rw [logFactor, Complex.norm_exp, exp_le_exp]
    apply (Complex.re_le_norm _).trans
    apply tsum_of_norm_bounded hs
    intro i
    apply (h.term_le i z).trans
    rw [mem_sphere_zero_iff_norm.mp hz]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpR _) h.positive.le
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hu hb
  have hj : (0 : ℝ) < j.factorial := by positivity
  have hc : ‖logCoeff b j‖ * R ^ j ≤ K := by
    rw [logCoeff, norm_mul, norm_inv, Complex.norm_natCast]
    rw [le_div_iff₀ (pow_pos hR j)] at ht
    calc (j.factorial : ℝ)⁻¹ * ‖iteratedDeriv j (logFactor b) 0‖ * R ^ j
        = (j.factorial : ℝ)⁻¹ * (‖iteratedDeriv j (logFactor b) 0‖ * R ^ j) := by ring
      _ ≤ (j.factorial : ℝ)⁻¹ * (j.factorial * K) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = K := by field_simp
  have hRp : R ^ 2 * (p : ℝ) = 1 := by
    rw [← rpow_natCast, ← rpow_mul hp₀.le, ← rpow_add_one hp₀.ne']
    norm_num
  calc ‖logCoeff b j‖ ^ 2 = ‖logCoeff b j‖ ^ 2 * (R ^ 2 * (p : ℝ)) ^ j := by
        rw [hRp, one_pow, mul_one]
    _ = (‖logCoeff b j‖ * R ^ j) ^ 2 * (p : ℝ) ^ j := by ring
    _ ≤ K ^ 2 * (p : ℝ) ^ j := by gcongr

theorem Member.inverse {a : Coeff} (ha : Member a) :
    ∃ θ C : ℝ, ∃ b : ℕ → ℕ → ℂ, (∀ p : ℕ, p.Prime → LogBound p θ C (b p)) ∧
      a * complete (fun p => logCoeff (fun j => -b p j)) = 1 := by
  obtain ⟨θ, C, hθ, hC, he⟩ := ha.euler
  choose! b hb using he
  have ht (p : ℕ) (hp : p.Prime) : LogBound p θ C (b p) := ⟨hp, hθ, hC, (hb p hp).2.1⟩
  refine ⟨θ, C, b, ht, ?_⟩
  set c := fun p => logCoeff (fun j => -b p j)
  have hc₀ (p : ℕ) : c p 0 = 1 := logCoeff_zero _
  obtain ⟨d, hd⟩ := complete_growth (c := c) (by positivity : 0 < 2 * C)
    (fun p hp => (ht p hp).neg.coefficient)
  have hsum (s : ℂ) (hs : d + 1 < s.re) : LSeriesSummable (complete c) s := by
    apply LSeriesSummable_of_le_const_mul_rpow hs
    exact ⟨1, fun n hn => by rw [add_sub_cancel_right, one_mul]; exact hd n hn⟩
  have hL (s : ℂ) (hs : 1 < s.re) (hs' : d + 1 < s.re) :
      LSeries a s * LSeries (complete c) s = 1 := by
    have h₁ := hasProd_of_LSeries ha.mult (ha.ramanujan.summable hs).hasSum
    have h₂ := hasProd_of_LSeries (complete_mult c) (hsum s hs').hasSum
    refine (h₁.mul h₂).unique (hasProd_one.congr_fun ?_)
    intro p
    rw [← localSeries_eval, ← localSeries_eval]
    have hz := prime_power_lt p.property hs
    obtain ⟨l, h₄, h₅⟩ := (hb _ p.property).2.2 _ hz
    have h₆ := (ht _ p.property).neg.series hz
    rw [localSeries, localSeries, h₅.tsum_eq]
    simp_rw [complete_pp p.property (hc₀ _)]
    rw [h₆.tsum_eq, logFactor, localLog_neg, localLog, h₄.tsum_eq, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero]
  have hm (s : ℂ) (hs : 1 < s.re) (hs' : d + 1 < s.re) :
      LSeriesSummable (⇑(a * complete c)) s :=
    ArithmeticFunction.LSeriesSummable_mul (ha.ramanujan.summable hs) (hsum s hs')
  have h₁ : LSeries.abscissaOfAbsConv (⇑(a * complete c)) < ⊤ :=
    (hm ((max 1 (d + 1) + 1 : ℝ) : ℂ) (by simp) (by simp)).abscissaOfAbsConv_le.trans_lt
      (EReal.coe_lt_top _)
  have h₂ : LSeries.abscissaOfAbsConv (1 : Coeff) < ⊤ :=
    (unit_series 2).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  ext n
  by_cases hn : n = 0
  · simp [hn]
  apply LSeries.eq_of_LSeries_eventually_eq h₁ h₂ _ hn
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (d + 1)] with x hx hx'
  rw [ArithmeticFunction.LSeries_mul' (ha.ramanujan.summable hx) (hsum x hx'), hL x hx hx',
    (unit_series x).LSeries_eq]

theorem inverse_prime_power {a μ : Coeff} (h : a * μ = 1) (ha : a 1 = 1) {p : ℕ}
    (hp : p.Prime) {j : ℕ} (hj : 0 < j) :
    μ (p ^ j) = -∑ i ∈ range j, a (p ^ (j - i)) * μ (p ^ i) := by
  have he := congrArg (fun f : Coeff => f (p ^ j)) h
  rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne',
    ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun x y => a x * μ y),
    Nat.sum_divisors_prime_pow hp, sum_range_succ, Nat.div_self (pow_pos hp.pos j), ha,
    one_mul] at he
  have hs : ∑ i ∈ range j, a (p ^ j / p ^ i) * μ (p ^ i) =
      ∑ i ∈ range j, a (p ^ (j - i)) * μ (p ^ i) :=
    sum_congr rfl fun i hi => by
      rw [Nat.pow_div (mem_range.mp hi).le hp.pos]
  rw [hs] at he
  linear_combination he

theorem inverse_bound {a μ : Coeff} (h : a * μ = 1) (ha : a 1 = 1) {A ε : ℝ} (hA : 0 ≤ A)
    (hb : ∀ n : ℕ, ‖a n‖ ≤ A * (n : ℝ) ^ ε) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ‖μ (p ^ j)‖ ≤ ((A + 1) * (p : ℝ) ^ ε) ^ j := by
  have hμ : μ 1 = 1 := by
    have := congrArg (fun f : Coeff => f 1) h
    simpa [ha] using this
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hμ]
    rw [inverse_prime_power h ha hp hj, norm_neg]
    set P := (p : ℝ) ^ ε
    have hP : 0 ≤ P := by positivity
    have hg := geom_sum_mul (A + 1) j
    rw [add_sub_cancel_right] at hg
    calc ‖∑ i ∈ range j, a (p ^ (j - i)) * μ (p ^ i)‖
        ≤ ∑ i ∈ range j, A * (A + 1) ^ i * P ^ j := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
          have hij : i < j := mem_range.mp hi
          rw [norm_mul]
          have h₁ : ‖a (p ^ (j - i))‖ ≤ A * P ^ (j - i) := by
            have := hb (p ^ (j - i))
            rwa [Nat.cast_pow, ← rpow_natCast_mul (Nat.cast_nonneg _), mul_comm (↑(j - i) : ℝ) ε,
              rpow_mul_natCast (Nat.cast_nonneg _)] at this
          have h₂ : P ^ j = P ^ (j - i) * P ^ i := by
            rw [← pow_add, Nat.sub_add_cancel hij.le]
          calc ‖a (p ^ (j - i))‖ * ‖μ (p ^ i)‖ ≤ A * P ^ (j - i) * ((A + 1) * P) ^ i :=
                mul_le_mul h₁ (ih i hij) (norm_nonneg _) (by positivity)
            _ = A * (A + 1) ^ i * P ^ j := by rw [h₂, mul_pow]; ring
      _ = P ^ j * ((A + 1) ^ j - 1) := by
          rw [← hg, sum_mul, mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ ((A + 1) * P) ^ j := by
          rw [mul_pow]
          nlinarith [pow_nonneg hP j]

end Selberg
