module

public import SelbergDefinitions.Interpolation.JAbel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.Interpolation

theorem short_block {b : ℕ → ℂ} {Cb ε : ℝ} (hb : ShortB b Cb ε) (hCb : 0 ≤ Cb) {l a e : ℕ}
    (h1 : a < e → 2 ^ l ≤ a) (h2 : e ≤ 2 * 2 ^ l) :
    ‖∑ n ∈ Ico a e, b n‖ ≤ Cb * (((2 : ℝ) ^ l) ^ ε * √((e - a : ℕ) : ℝ)) := by
  by_cases hae : a < e
  · have h := hb l a (e - a) (h1 hae) (by omega)
    rwa [Nat.add_sub_cancel' hae.le] at h
  · rw [Ico_eq_empty (by omega), sum_empty, norm_zero]
    positivity

theorem short3 {b : ℕ → ℂ} {Cb ε : ℝ} (hb : ShortB b Cb ε) (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) {a e : ℕ}
    (ha : 1 ≤ a) (hae : a ≤ e) (he : e ≤ 4 * a) :
    ‖∑ n ∈ Ico a e, b n‖ ≤ 3 * Cb * (4 * (e : ℝ)) ^ ε * √((e - a : ℕ) : ℝ) := by
  set l := Nat.log 2 a with hl
  have hla : 2 ^ l ≤ a := Nat.pow_log_le_self 2 (by omega)
  have hal : a < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  set e1 := min e (2 ^ (l + 1))
  set e2 := min e (2 ^ (l + 2))
  have he1 : a ≤ e1 := le_min hae hal.le
  have he12 : e1 ≤ e2 := min_le_min_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have he2 : e2 ≤ e := min_le_left _ _
  have hsplit : ∑ n ∈ Ico a e, b n =
      ∑ n ∈ Ico a e1, b n + ∑ n ∈ Ico e1 e2, b n + ∑ n ∈ Ico e2 e, b n := by
    rw [sum_Ico_consecutive _ he1 he12, sum_Ico_consecutive _ (he1.trans he12) he2]
  have hp : ∀ k : ℕ, k ≤ l + 2 → ((2 : ℝ) ^ k) ^ ε ≤ (4 * (e : ℝ)) ^ ε := by
    intro k hk
    apply rpow_le_rpow (by positivity) _ hε
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ (l + 2) := pow_le_pow_right₀ (by norm_num) hk
    have h2 : ((2 ^ l : ℕ) : ℝ) ≤ a := by exact_mod_cast hla
    have h3 : (a : ℝ) ≤ e := by exact_mod_cast hae
    push_cast at h2
    rw [pow_add] at h1
    nlinarith
  have hsq : ∀ u v : ℕ, a ≤ u → v ≤ e → √((v - u : ℕ) : ℝ) ≤ √((e - a : ℕ) : ℝ) := by
    intro u v hu hv
    apply Real.sqrt_le_sqrt
    exact_mod_cast (by omega : v - u ≤ e - a)
  have b1 := short_block hb hCb (l := l) (a := a) (e := e1) (fun _ => hla)
    (by rw [pow_succ] at *; omega)
  have b2 := short_block hb hCb (l := l + 1) (a := e1) (e := e2)
    (fun h => by
      have : e1 = 2 ^ (l + 1) := by omega
      omega)
    (by have : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by rw [pow_succ]; ring
        omega)
  have b3 := short_block hb hCb (l := l + 2) (a := e2) (e := e)
    (fun h => by
      have : e2 = 2 ^ (l + 2) := by omega
      omega)
    (by
      have h8 : 2 * 2 ^ (l + 2) = 4 * 2 ^ (l + 1) := by rw [pow_succ]; ring
      omega)
  rw [hsplit]
  have hS : 0 ≤ √((e - a : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hpos : 0 ≤ (4 * (e : ℝ)) ^ ε := by positivity
  have c1 : Cb * (((2 : ℝ) ^ l) ^ ε * √((e1 - a : ℕ) : ℝ)) ≤
      Cb * ((4 * (e : ℝ)) ^ ε * √((e - a : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hp l (by omega)) (hsq a e1 le_rfl (min_le_left _ _))
      (Real.sqrt_nonneg _) hpos) hCb
  have c2 : Cb * (((2 : ℝ) ^ (l + 1)) ^ ε * √((e2 - e1 : ℕ) : ℝ)) ≤
      Cb * ((4 * (e : ℝ)) ^ ε * √((e - a : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hp (l + 1) (by omega)) (hsq e1 e2 he1 he2)
      (Real.sqrt_nonneg _) hpos) hCb
  have c3 : Cb * (((2 : ℝ) ^ (l + 2)) ^ ε * √((e - e2 : ℕ) : ℝ)) ≤
      Cb * ((4 * (e : ℝ)) ^ ε * √((e - a : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hp (l + 2) le_rfl) (hsq e2 e (he1.trans he12) le_rfl)
      (Real.sqrt_nonneg _) hpos) hCb
  calc ‖∑ n ∈ Ico a e1, b n + ∑ n ∈ Ico e1 e2, b n + ∑ n ∈ Ico e2 e, b n‖
      ≤ ‖∑ n ∈ Ico a e1, b n‖ + ‖∑ n ∈ Ico e1 e2, b n‖ + ‖∑ n ∈ Ico e2 e, b n‖ := norm_add₃_le
    _ ≤ 3 * (Cb * ((4 * (e : ℝ)) ^ ε * √((e - a : ℕ) : ℝ))) := by linarith
    _ = 3 * Cb * (4 * (e : ℝ)) ^ ε * √((e - a : ℕ) : ℝ) := by ring

theorem abel_swap (b : ℕ → ℂ) (s e : ℕ) :
    ∑ m ∈ Ico s e, b m * ((m : ℂ) - s) = ∑ t ∈ Ico s e, ∑ m ∈ Ico (t + 1) e, b m := by
  rcases le_or_gt e s with hes | hse
  · rw [Ico_eq_empty (by omega), sum_empty, sum_empty]
  induction e, hse.le using Nat.le_induction with
  | base => simp
  | succ e hse' ih =>
    rw [sum_Ico_succ_top hse', sum_Ico_succ_top hse']
    have h2 : ∀ t ∈ Ico s e, ∑ m ∈ Ico (t + 1) (e + 1), b m = ∑ m ∈ Ico (t + 1) e, b m + b e := by
      intro t ht
      rw [sum_Ico_succ_top (by have := (mem_Ico.mp ht).2; omega)]
    rw [sum_congr rfl h2, sum_add_distrib, sum_const, Nat.card_Ico, Ico_self, sum_empty, add_zero]
    rcases hse'.eq_or_lt with rfl | hlt
    · simp
    · rw [ih hlt]
      simp only [nsmul_eq_mul]
      push_cast [Nat.cast_sub hse']
      ring

theorem affine_sum {b : ℕ → ℂ} {Cb ε : ℝ} (hb : ShortB b Cb ε) (hCb : 0 ≤ Cb) (hε : 0 ≤ ε)
    {s e : ℕ} (hs : 1 ≤ s) (hse : s ≤ e) (he : e ≤ 4 * s) (α β : ℂ) :
    ‖∑ m ∈ Ico s e, b m * (α + β * ((m : ℂ) - s))‖ ≤
      (‖α‖ + ‖β‖ * ((e - s : ℕ) : ℝ)) * (3 * Cb * (4 * (e : ℝ)) ^ ε * √((e - s : ℕ) : ℝ)) := by
  set B := 3 * Cb * (4 * (e : ℝ)) ^ ε * √((e - s : ℕ) : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have e1 : ∑ m ∈ Ico s e, b m * (α + β * ((m : ℂ) - s)) =
      α * ∑ m ∈ Ico s e, b m + β * ∑ t ∈ Ico s e, ∑ m ∈ Ico (t + 1) e, b m := by
    rw [← abel_swap, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  have hmain := short3 hb hCb hε hs hse he
  have hinner : ∀ t ∈ Ico s e, ‖∑ m ∈ Ico (t + 1) e, b m‖ ≤ B := by
    intro t ht
    have ht' := mem_Ico.mp ht
    refine (short3 hb hCb hε (by omega) (by omega) (by omega)).trans ?_
    rw [hB]
    have hq : √((e - (t + 1) : ℕ) : ℝ) ≤ √((e - s : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : e - (t + 1) ≤ e - s))
    have : 0 ≤ 3 * Cb * (4 * (e : ℝ)) ^ ε := by positivity
    exact mul_le_mul_of_nonneg_left hq this
  have hsum : ‖∑ t ∈ Ico s e, ∑ m ∈ Ico (t + 1) e, b m‖ ≤ ((e - s : ℕ) : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum hinner).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [e1]
  calc ‖α * ∑ m ∈ Ico s e, b m + β * ∑ t ∈ Ico s e, ∑ m ∈ Ico (t + 1) e, b m‖
      ≤ ‖α‖ * ‖∑ m ∈ Ico s e, b m‖ + ‖β‖ * ‖∑ t ∈ Ico s e, ∑ m ∈ Ico (t + 1) e, b m‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ ‖α‖ * B + ‖β‖ * (((e - s : ℕ) : ℝ) * B) := by gcongr
    _ = (‖α‖ + ‖β‖ * ((e - s : ℕ) : ℝ)) * B := by ring

end Selberg.Interpolation
