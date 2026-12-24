module

public import B0092.Orth.Cube
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Round

@[expose] public section

namespace B0092

open Finset Real

noncomputable def distToNearestInt (t : ℝ) : ℝ := |t - round t|

theorem distToNearestInt_le_half (t : ℝ) : distToNearestInt t ≤ 1 / 2 := abs_sub_round t

theorem distToNearestInt_le_abs (t : ℝ) : distToNearestInt t ≤ |t| := by
  unfold distToNearestInt
  have h := round_le t 0
  rw [Int.cast_zero, sub_zero] at h
  exact h

theorem abs_cos_pi_mul_le_exp (t : ℝ) :
    |cos (π * t)| ≤ exp (-2 * distToNearestInt t ^ 2) := by
  set s := t - round t with hs
  have hs2 : |s| ≤ 1 / 2 := abs_sub_round t
  have ht : π * t = π * s + (round t : ℤ) * π := by rw [hs]; ring
  have hcos : |cos (π * t)| = cos (π * s) := by
    rw [ht, cos_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
    refine abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    · nlinarith [abs_le.mp hs2, pi_pos]
    · nlinarith [abs_le.mp hs2, pi_pos]
  have hle : cos (π * s) ≤ 1 - 2 / π ^ 2 * (π * s) ^ 2 := by
    refine cos_le_one_sub_mul_cos_sq ?_
    rw [abs_mul, abs_of_pos pi_pos]
    nlinarith [pi_pos, abs_nonneg s]
  have hsq : 2 / π ^ 2 * (π * s) ^ 2 = 2 * distToNearestInt t ^ 2 := by
    unfold distToNearestInt
    rw [← hs, sq_abs]
    field_simp
  rw [hcos]
  calc cos (π * s) ≤ 1 - 2 * distToNearestInt t ^ 2 := by linarith
    _ ≤ exp (-2 * distToNearestInt t ^ 2) := by
        have := add_one_le_exp (-2 * distToNearestInt t ^ 2)
        linarith

noncomputable def cubeSum {n : ℕ} (θ : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ j, if x j then θ j else 0

theorem cubeSum_cons {n : ℕ} (θ : Fin (n + 1) → ℝ) (b : Bool) (x : Fin n → Bool) :
    cubeSum θ (Fin.cons b x) = (if b then θ 0 else 0) + cubeSum (fun j => θ j.succ) x := by
  unfold cubeSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem abs_sum_cos_cube_le {n : ℕ} (θ : Fin n → ℝ) (α : ℝ) :
    |∑ x : Fin n → Bool, cos (α + 2 * π * cubeSum θ x)| ≤ 2 ^ n * ∏ j, |cos (π * θ j)| := by
  induction n generalizing α with
  | zero =>
    simp only [Fintype.sum_unique, pow_zero, univ_eq_empty, prod_empty, mul_one]
    exact abs_cos_le_one _
  | succ n ih =>
    rw [sum_cube_succ]
    have hpair : ∀ x : Fin n → Bool,
        cos (α + 2 * π * cubeSum θ (Fin.cons true x)) +
          cos (α + 2 * π * cubeSum θ (Fin.cons false x)) =
        2 * cos (π * θ 0) * cos ((α + π * θ 0) + 2 * π * cubeSum (fun j => θ j.succ) x) := by
      intro x
      rw [cubeSum_cons, cubeSum_cons, cos_add_cos]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [mul_assoc, mul_comm (cos _) (cos _), ← mul_assoc]
      congr 2
      · congr 1
        ring
      · ring
    simp_rw [hpair]
    rw [← mul_sum, abs_mul, abs_mul, Fin.prod_univ_succ, pow_succ]
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    rw [h2]
    have h := ih (fun j => θ j.succ) (α + π * θ 0)
    have h0 := abs_nonneg (cos (π * θ 0))
    calc 2 * |cos (π * θ 0)| *
          |∑ x : Fin n → Bool, cos (α + π * θ 0 + 2 * π * cubeSum (fun j => θ j.succ) x)| ≤
        2 * |cos (π * θ 0)| * (2 ^ n * ∏ j : Fin n, |cos (π * θ j.succ)|) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 ^ n * 2 * (|cos (π * θ 0)| * ∏ j : Fin n, |cos (π * θ j.succ)|) := by ring

theorem sum_distToNearestInt_sq_le {n : ℕ} (θ : Fin n → ℝ) (β : ℝ) (k : (Fin n → Bool) → ℤ)
    {η : ℝ} (hη : 2 * π ^ 2 * η ≤ 1 / 2)
    (h : (∑ x, (cubeSum θ x - β - k x) ^ 2) / 2 ^ n ≤ η) :
    ∑ j, distToNearestInt (θ j) ^ 2 ≤ 2 * π ^ 2 * η := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hη0 : 0 ≤ η :=
    le_trans (div_nonneg (sum_nonneg fun x _ => sq_nonneg _) h2n.le) h
  set S := ∑ j, distToNearestInt (θ j) ^ 2
  set a := 2 * π ^ 2 * η
  have hcos : ∀ x, 1 - 2 * π ^ 2 * (cubeSum θ x - β - k x) ^ 2 ≤
      cos (-(2 * π * β) + 2 * π * cubeSum θ x) := by
    intro x
    have e : -(2 * π * β) + 2 * π * cubeSum θ x =
        2 * π * (cubeSum θ x - β - k x) + (k x : ℤ) * (2 * π) := by ring
    rw [e, cos_add_int_mul_two_pi]
    have := one_sub_sq_div_two_le_cos (x := 2 * π * (cubeSum θ x - β - k x))
    nlinarith
  have hlow : 2 ^ n * (1 - a) ≤ ∑ x : Fin n → Bool, cos (-(2 * π * β) + 2 * π * cubeSum θ x) := by
    have hs := sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin n → Bool))) => hcos x
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← mul_sum] at hs
    have h' : ∑ x, (cubeSum θ x - β - k x) ^ 2 ≤ 2 ^ n * η := by
      rwa [div_le_iff₀ h2n, mul_comm] at h
    push_cast at hs
    nlinarith [pi_pos]
  have hup := (le_abs_self _).trans (abs_sum_cos_cube_le θ (-(2 * π * β)))
  have hprod : ∏ j, |cos (π * θ j)| ≤ exp (-2 * S) := by
    rw [show -2 * S = ∑ j, -2 * distToNearestInt (θ j) ^ 2 by rw [mul_sum], exp_sum]
    exact prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => abs_cos_pi_mul_le_exp (θ j)
  have hexp : 1 - a ≤ exp (-2 * S) := by
    have := hlow.trans (hup.trans (mul_le_mul_of_nonneg_left hprod h2n.le))
    exact le_of_mul_le_mul_left this h2n
  have ha : 0 ≤ a := by positivity
  have h1a : 0 < 1 - a := by linarith
  have hlog := log_le_log h1a hexp
  rw [log_exp] at hlog
  have hl := one_sub_inv_le_log_of_pos h1a
  have hinv : (1 - a)⁻¹ ≤ 1 + 2 * a := by
    rw [inv_le_iff_one_le_mul₀ h1a]
    nlinarith
  linarith

end B0092
