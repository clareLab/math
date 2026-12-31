module

public import B0198.Arithmetic.SupportLog
public import B0198.Arithmetic.ModulusLog

public section

namespace B0198.Arithmetic

open Finset NumberField Filter
open scoped Classical

variable {F : Type*} [Field F] [NumberField F]

theorem weightedSupport_sum (P : Finset (PrimeIdeal F)) {D : ℝ} (hd : 0 < D) :
    ∑ t ∈ P.powerset, D ^ (1 + t.card) / supportNorm t ≤
      D * Real.exp (D * ∑ p ∈ P, (primeNorm p)⁻¹) := by
  let f (p : PrimeIdeal F) := D * (primeNorm p)⁻¹
  have he (t : Finset (PrimeIdeal F)) : D ^ (1 + t.card) / supportNorm t =
      D * ∏ p ∈ t, f p := by
    simp only [f, prod_mul_distrib, prod_const, prod_inv_distrib, supportNorm, norm_supportIdeal,
      pow_add, pow_one, div_eq_mul_inv, mul_assoc]
  simp_rw [he, ← mul_sum, ← prod_one_add]
  apply mul_le_mul_of_nonneg_left _ hd.le
  rw [mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p _
    exact add_nonneg zero_le_one (mul_pos hd (inv_pos.mpr (primeNorm_pos p))).le
  intro p _
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem affine_log_le_mul {c : ℝ} (hc : 0 < c) (A B : ℝ) :
    ∀ᶠ b : ℝ in atTop, A + B * Real.log b ≤ c * b := by
  filter_upwards [affine_log_le_quarter (A / (4 * c)) (B / (4 * c))] with b h
  rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ (by positivity)] at h
  linarith

theorem smallPrime_sum (F : Type*) [Field F] [NumberField F] {D c : ℝ} (hd : 0 < D)
    (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop,
      ∑ t ∈ (primesUpTo F (Real.exp (b ^ 8))).powerset, D ^ (1 + t.card) / supportNorm t ≤
        D * Real.exp (c * b) := by
  obtain ⟨B, _, hB⟩ := mertens_exp_pow F 8 (by decide)
  filter_upwards [hB, affine_log_le_mul hc (D * B) (D * 8)] with b hb he
  refine (weightedSupport_sum _ hd).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hd.le)
  simp only [reciprocalSum, filter_true, Nat.cast_ofNat] at hb
  linarith only [mul_le_mul_of_nonneg_left hb hd.le, he]

theorem smallPart_log_le {b : ℝ} (hb : 1 ≤ b) {t : Finset (PrimeIdeal F)}
    (ht : t ⊆ primesUpTo F (Real.exp (b ^ 8))) (hn : (t.card : ℝ) ≤ b ^ (1 / 10 : ℝ)) :
    Real.log (supportNorm t) ≤ b ^ 9 := by
  rw [supportNorm, norm_supportIdeal, Real.log_prod (fun p _ => (primeNorm_pos p).ne')]
  have he (p) (hp : p ∈ t) : Real.log (primeNorm p) ≤ b ^ 8 :=
    (Real.log_le_iff_le_exp (primeNorm_pos p)).mpr
      ((mem_primesUpTo (Real.exp_pos _).le p).mp (ht hp))
  refine (sum_le_sum he).trans ?_
  have h := hn.trans ((Real.rpow_le_rpow_of_exponent_le hb
    (show (1 / 10 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  rw [sum_const, nsmul_eq_mul, show b ^ 9 = b * b ^ 8 by ring]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem log_cutoff : ∀ᶠ b : ℝ in atTop, 2 * b ^ 9 ≤ Real.exp b := by
  filter_upwards [affine_log_le_mul zero_lt_one (Real.log 2) 9, eventually_gt_atTop 0]
    with b hb hp
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Nat.cast_ofNat]
  simpa using hb

end B0198.Arithmetic
