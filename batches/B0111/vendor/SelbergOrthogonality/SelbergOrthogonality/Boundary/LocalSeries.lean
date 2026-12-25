module

public import SelbergOrthogonality.Boundary.EulerFactor
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section

open Filter Topology Complex Finset

namespace Selberg.Boundary

def tailConst (K : ℕ) : ℝ := ∑' e : ℕ, ((e : ℝ) + 3) ^ (K + 1) * (1 / 2) ^ e

theorem summable_tailConst (K : ℕ) :
    Summable fun e : ℕ => ((e : ℝ) + 3) ^ (K + 1) * (1 / 2 : ℝ) ^ e := by
  have h := (summable_nat_add_iff 3).mpr
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (K + 1) (r := 1 / 2) (by norm_num))
  refine (h.mul_left 8).congr fun e => ?_
  push_cast
  rw [pow_add]
  ring

theorem tailConst_nonneg (K : ℕ) : 0 ≤ tailConst K :=
  tsum_nonneg fun e => by positivity

def localDeriv (c : ℕ → ℂ) (w : ℂ) : ℂ := ∑' e : ℕ, (e : ℂ) * c e * w ^ e

def CoeffGrowth (K : ℕ) (c : ℕ → ℂ) : Prop := c 0 = 1 ∧ ∀ e, ‖c e‖ ≤ ((e : ℝ) + 1) ^ K

theorem growth_le (K e : ℕ) : ((e : ℝ) + 1) ^ K ≤ ((e : ℝ) + 3) ^ (K + 1) :=
  calc ((e : ℝ) + 1) ^ K ≤ ((e : ℝ) + 3) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
    _ ≤ ((e : ℝ) + 3) ^ (K + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ K)

theorem term_bound {K : ℕ} {c : ℕ → ℂ} (hc : CoeffGrowth K c) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2)
    (e : ℕ) : ‖c e * w ^ e‖ ≤ ((e : ℝ) + 3) ^ (K + 1) * (1 / 2) ^ e := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul ((hc.2 e).trans (growth_le K e)) (pow_le_pow_left₀ (norm_nonneg _) hw e)
    (by positivity) (by positivity)

theorem deriv_term_bound {K : ℕ} {c : ℕ → ℂ} (hc : CoeffGrowth K c) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2)
    (e : ℕ) : ‖(e : ℂ) * c e * w ^ e‖ ≤ ((e : ℝ) + 3) ^ (K + 1) * (1 / 2) ^ e := by
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have h1 : (e : ℝ) * ‖c e‖ ≤ ((e : ℝ) + 3) ^ (K + 1) := by
    calc (e : ℝ) * ‖c e‖ ≤ ((e : ℝ) + 3) * ((e : ℝ) + 3) ^ K :=
          mul_le_mul (by linarith) ((hc.2 e).trans (pow_le_pow_left₀ (by positivity)
            (by linarith) K)) (norm_nonneg _) (by positivity)
      _ = ((e : ℝ) + 3) ^ (K + 1) := by ring
  exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hw e) (by positivity) (by positivity)

theorem summable_local {K : ℕ} {c : ℕ → ℂ} (hc : CoeffGrowth K c) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    Summable fun e => c e * w ^ e :=
  Summable.of_norm_bounded (summable_tailConst K) (term_bound hc hw)

theorem summable_localDeriv {K : ℕ} {c : ℕ → ℂ} (hc : CoeffGrowth K c) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 2) : Summable fun e : ℕ => (e : ℂ) * c e * w ^ e :=
  Summable.of_norm_bounded (summable_tailConst K) (deriv_term_bound hc hw)

theorem norm_c_one_le {K : ℕ} {c : ℕ → ℂ} (hc : CoeffGrowth K c) : ‖c 1‖ ≤ 2 ^ K := by
  have := hc.2 1
  norm_num at this
  exact this

theorem localValue_tail {K : ℕ} {c : ℕ → ℂ} (hc : CoeffGrowth K c) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖localValue c w - 1 - c 1 * w‖ ≤ tailConst K * ‖w‖ ^ 2 := by
  have hs := summable_local hc hw
  have hsplit := hs.sum_add_tsum_nat_add 2
  rw [localValue, ← hsplit]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one, hc.1]
  rw [show 1 + c 1 * w + ∑' e, c (e + 2) * w ^ (e + 2) - 1 - c 1 * w =
    ∑' e, c (e + 2) * w ^ (e + 2) by ring]
  rw [tailConst, ← tsum_mul_right]
  refine tsum_of_norm_bounded ((summable_tailConst K).mul_right _).hasSum fun e => ?_
  rw [norm_mul, norm_pow, pow_add]
  have h1 : ‖c (e + 2)‖ ≤ ((e : ℝ) + 3) ^ (K + 1) := by
    have h := growth_le K (e + 2)
    have h' : (((e + 2 : ℕ) : ℝ) + 1) ^ K = ((e : ℝ) + 3) ^ K := by push_cast; ring_nf
    have h'' : ((e : ℝ) + 3) ^ K ≤ ((e : ℝ) + 3) ^ (K + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ K)
    exact (hc.2 _).trans (h'.le.trans h'')
  have h2 : ‖w‖ ^ e ≤ (1 / 2) ^ e := pow_le_pow_left₀ (norm_nonneg _) hw e
  calc ‖c (e + 2)‖ * (‖w‖ ^ e * ‖w‖ ^ 2) ≤ ((e : ℝ) + 3) ^ (K + 1) * ((1 / 2) ^ e * ‖w‖ ^ 2) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
          (by positivity)
    _ = _ := by ring

theorem localDeriv_tail {K : ℕ} {c : ℕ → ℂ} (hc : CoeffGrowth K c) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖localDeriv c w - c 1 * w‖ ≤ tailConst K * ‖w‖ ^ 2 := by
  have hs := summable_localDeriv hc hw
  have hsplit := hs.sum_add_tsum_nat_add 2
  rw [localDeriv, ← hsplit]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]
  rw [show c 1 * w + ∑' e, ((e + 2 : ℕ) : ℂ) * c (e + 2) * w ^ (e + 2) - c 1 * w =
    ∑' e, ((e + 2 : ℕ) : ℂ) * c (e + 2) * w ^ (e + 2) by ring]
  rw [tailConst, ← tsum_mul_right]
  refine tsum_of_norm_bounded ((summable_tailConst K).mul_right _).hasSum fun e => ?_
  rw [norm_mul, norm_mul, norm_pow, pow_add, Complex.norm_natCast]
  have h1 : ((e + 2 : ℕ) : ℝ) * ‖c (e + 2)‖ ≤ ((e : ℝ) + 3) ^ (K + 1) := by
    calc ((e + 2 : ℕ) : ℝ) * ‖c (e + 2)‖ ≤ ((e : ℝ) + 3) * ((e : ℝ) + 3) ^ K :=
          mul_le_mul (by push_cast; linarith) ((hc.2 _).trans (by
            push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) K))
            (norm_nonneg _) (by positivity)
      _ = ((e : ℝ) + 3) ^ (K + 1) := by ring
  have h2 : ‖w‖ ^ e ≤ (1 / 2) ^ e := pow_le_pow_left₀ (norm_nonneg _) hw e
  calc ((e + 2 : ℕ) : ℝ) * ‖c (e + 2)‖ * (‖w‖ ^ e * ‖w‖ ^ 2) ≤
        ((e : ℝ) + 3) ^ (K + 1) * ((1 / 2) ^ e * ‖w‖ ^ 2) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
          (by positivity)
    _ = _ := by ring

def smallRad (K : ℕ) : ℝ := 1 / (2 * (2 ^ K + tailConst K + 1))

theorem smallRad_pos (K : ℕ) : 0 < smallRad K := by
  have := tailConst_nonneg K
  unfold smallRad
  positivity

theorem smallRad_le (K : ℕ) : smallRad K ≤ 1 / 2 := by
  have := tailConst_nonneg K
  unfold smallRad
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  nlinarith

theorem localValue_sub_one_le {K : ℕ} {c : ℕ → ℂ} (hc : CoeffGrowth K c) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 2) : ‖localValue c w - 1‖ ≤ (2 ^ K + tailConst K) * ‖w‖ := by
  have h1 := localValue_tail hc hw
  have h2 := norm_c_one_le hc
  have hw1 : ‖w‖ ≤ 1 := hw.trans (by norm_num)
  have hM := tailConst_nonneg K
  calc ‖localValue c w - 1‖ = ‖(localValue c w - 1 - c 1 * w) + c 1 * w‖ := by ring_nf
    _ ≤ ‖localValue c w - 1 - c 1 * w‖ + ‖c 1 * w‖ := norm_add_le _ _
    _ ≤ tailConst K * ‖w‖ ^ 2 + 2 ^ K * ‖w‖ := by
        rw [norm_mul]
        exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    _ ≤ (2 ^ K + tailConst K) * ‖w‖ := by
        have hsq : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
        nlinarith [mul_le_mul_of_nonneg_left hsq hM]

theorem localValue_near_one {K : ℕ} {c : ℕ → ℂ} (hc : CoeffGrowth K c) {w : ℂ}
    (hw : ‖w‖ ≤ smallRad K) : ‖localValue c w - 1‖ ≤ 1 / 2 := by
  have hw2 := hw.trans (smallRad_le K)
  refine (localValue_sub_one_le hc hw2).trans ?_
  have hM := tailConst_nonneg K
  have hpos : 0 < 2 * (2 ^ K + tailConst K + 1) := by positivity
  calc (2 ^ K + tailConst K) * ‖w‖ ≤ (2 ^ K + tailConst K + 1) * smallRad K :=
        mul_le_mul (by linarith) hw (norm_nonneg _) (by positivity)
    _ = 1 / 2 := by unfold smallRad; field_simp

def logConst (K : ℕ) : ℝ := 2 * (tailConst K + 2 ^ K * 2 ^ K + 2 ^ K * tailConst K)

theorem logDeriv_local {K : ℕ} {c : ℕ → ℂ} (hc : CoeffGrowth K c) {w : ℂ}
    (hw : ‖w‖ ≤ smallRad K) :
    ‖localDeriv c w / localValue c w - c 1 * w‖ ≤ logConst K * ‖w‖ ^ 2 := by
  have hw2 := hw.trans (smallRad_le K)
  have hw1 : ‖w‖ ≤ 1 := hw2.trans (by norm_num)
  have hV := localValue_near_one hc hw
  have hVn : 1 / 2 ≤ ‖localValue c w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (localValue c w)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hV0 : localValue c w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hVn
    norm_num at hVn
  have hN := localDeriv_tail hc hw2
  have hT := localValue_tail hc hw2
  have h1 := norm_c_one_le hc
  have hM := tailConst_nonneg K
  have hsub := localValue_sub_one_le hc hw2
  have key : localDeriv c w / localValue c w - c 1 * w =
      ((localDeriv c w - c 1 * w) - c 1 * w * (localValue c w - 1)) / localValue c w := by
    field_simp
    ring
  rw [key, norm_div]
  rw [div_le_iff₀ (by linarith)]
  have hnum : ‖(localDeriv c w - c 1 * w) - c 1 * w * (localValue c w - 1)‖ ≤
      (tailConst K + 2 ^ K * 2 ^ K + 2 ^ K * tailConst K) * ‖w‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have : ‖c 1‖ * ‖w‖ * ‖localValue c w - 1‖ ≤ 2 ^ K * ‖w‖ * ((2 ^ K + tailConst K) * ‖w‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hsub (norm_nonneg _)
        (by positivity)
    nlinarith
  have hw0 : 0 ≤ ‖w‖ ^ 2 := by positivity
  calc ‖(localDeriv c w - c 1 * w) - c 1 * w * (localValue c w - 1)‖ ≤
        (tailConst K + 2 ^ K * 2 ^ K + 2 ^ K * tailConst K) * ‖w‖ ^ 2 := hnum
    _ ≤ logConst K * ‖w‖ ^ 2 * ‖localValue c w‖ := by
        unfold logConst
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ tailConst K + 2 ^ K * 2 ^ K +
          2 ^ K * tailConst K) hw0]

theorem norm_cpow_neg_le {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  rw [norm_natCast_cpow_of_pos (by omega), neg_re]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    _ = 1 / p := by rw [Real.rpow_neg_one, one_div]
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)

theorem hasDerivAt_cpow_pow {p : ℕ} (hp : 0 < p) (e : ℕ) (s : ℂ) :
    HasDerivAt (fun s : ℂ => ((p : ℂ) ^ (-s)) ^ e)
      (-(Real.log p : ℂ) * ((e : ℂ) * ((p : ℂ) ^ (-s)) ^ e)) s := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : HasDerivAt (fun s : ℂ => (p : ℂ) ^ (-s)) ((p : ℂ) ^ (-s) * Complex.log p * (-1)) s :=
    (hasDerivAt_neg s).const_cpow (Or.inl hp0)
  have h2 := h1.pow e
  convert h2 using 1
  rw [← Complex.natCast_log]
  rcases e with _ | e
  · simp
  · push_cast
    rw [pow_succ]
    ring

theorem hasDerivAt_localValue {K : ℕ} {c : ℕ → ℂ} (hc : CoeffGrowth K c) {p : ℕ} (hp : 2 ≤ p)
    {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (fun s : ℂ => localValue c ((p : ℂ) ^ (-s)))
      (-(Real.log p : ℂ) * localDeriv c ((p : ℂ) ^ (-s))) s := by
  set U : Set ℂ := {s | 1 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := hs
  have hF : ∀ e : ℕ, DifferentiableOn ℂ (fun s : ℂ => c e * ((p : ℂ) ^ (-s)) ^ e) U :=
    fun e => fun x _ =>
      ((hasDerivAt_cpow_pow (by omega) e x).differentiableAt.const_mul (c e)).differentiableWithinAt
  have hb : ∀ (e : ℕ) (w : ℂ), w ∈ U →
      ‖c e * ((p : ℂ) ^ (-w)) ^ e‖ ≤ ((e : ℝ) + 3) ^ (K + 1) * (1 / 2) ^ e :=
    fun e w hw => term_bound hc (norm_cpow_neg_le hp (le_of_lt hw)) e
  have hdiff := differentiableOn_tsum_of_summable_norm (summable_tailConst K) hF hU hb
  have hsum := hasSum_deriv_of_summable_norm (summable_tailConst K) hF hU hb hsU
  have hderiv : ∀ e : ℕ, deriv (fun s : ℂ => c e * ((p : ℂ) ^ (-s)) ^ e) s =
      -(Real.log p : ℂ) * ((e : ℂ) * c e * ((p : ℂ) ^ (-s)) ^ e) := fun e => by
    rw [((hasDerivAt_cpow_pow (by omega) e s).const_mul (c e)).deriv]
    ring
  simp only [hderiv] at hsum
  have hval : deriv (fun w : ℂ => ∑' e : ℕ, c e * ((p : ℂ) ^ (-w)) ^ e) s =
      -(Real.log p : ℂ) * localDeriv c ((p : ℂ) ^ (-s)) := by
    rw [← hsum.tsum_eq, localDeriv, tsum_mul_left]
  have hd := (hdiff s hsU).differentiableAt (hU.mem_nhds hsU)
  rw [← hval]
  exact hd.hasDerivAt

theorem summable_log_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ => Real.log n * (n : ℝ) ^ (-σ) := by
  set ε := (σ - 1) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hs : Summable fun n : ℕ => (1 / ε) * (n : ℝ) ^ (ε - σ) :=
    (Real.summable_nat_rpow.mpr (by rw [hε]; linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · exact mul_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, Real.log_zero, zero_mul]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog := Real.log_le_rpow_div hn'.le hε0
      calc Real.log n * (n : ℝ) ^ (-σ) ≤ ((n : ℝ) ^ ε / ε) * (n : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = (1 / ε) * (n : ℝ) ^ (ε - σ) := by rw [sub_eq_add_neg, Real.rpow_add hn']; ring

theorem summable_primes_rpow {σ : ℝ} (hσ : 1 < σ) (C : ℝ) :
    Summable fun p : Nat.Primes => C * ((p : ℕ) : ℝ) ^ (-σ) :=
  ((Real.summable_nat_rpow.mpr (by linarith)).mul_left C).comp_injective Subtype.val_injective

theorem summable_primes_log_rpow {σ : ℝ} (hσ : 1 < σ) (C : ℝ) :
    Summable fun p : Nat.Primes => C * (Real.log (p : ℕ) * ((p : ℕ) : ℝ) ^ (-σ)) :=
  ((summable_log_rpow hσ).mul_left C).comp_injective Subtype.val_injective

theorem cpow_neg_norm_le_three_quarter {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
  rw [norm_natCast_cpow_of_pos (by omega), neg_re]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    have hpos : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith
  calc (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
    _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ 3 / 4 := hx

theorem norm_cpow_neg_le_inv {p : ℕ} (hp : 1 ≤ p) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ 1 / p := by
  rw [norm_natCast_cpow_of_pos (by omega), neg_re]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    _ = 1 / p := by rw [Real.rpow_neg_one, one_div]

end Selberg.Boundary
