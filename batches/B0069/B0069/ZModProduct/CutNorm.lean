module

public import B0056.Average
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace B0069

open Finset B0056
open scoped BigOperators ComplexConjugate

noncomputable section

theorem exp_eq_stdAddChar (m : ℕ) [NeZero m] (a : ZMod m) (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val * k : ℕ) : ℂ) / m) =
      ZMod.stdAddChar (a * (k : ZMod m)) := by
  rw [ZMod.stdAddChar_apply, ← ZMod.toCircle_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]

theorem norm_stdAddChar (m : ℕ) [NeZero m] (j : ZMod m) : ‖ZMod.stdAddChar j‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem sum_val_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n] (F : ℕ → M) :
    ∑ j : ZMod n, F j.val = ∑ k ∈ range n, F k :=
  Finset.sum_bij' (fun j _ => j.val) (fun k _ => (k : ZMod n))
    (fun j _ => mem_range.2 (ZMod.val_lt j)) (fun _ _ => mem_univ _)
    (fun j _ => ZMod.natCast_zmod_val j) (fun _ hk => ZMod.val_natCast_of_lt (mem_range.1 hk))
    (fun _ _ => rfl)

theorem sum_norm_expect_mul_stdAddChar_sq (m : ℕ) [NeZero m] (u : ZMod m → ℂ) :
    ∑ j : ZMod m, ‖𝔼 a, u a * ZMod.stdAddChar (a * j)‖ ^ 2 = 𝔼 a, ‖u a‖ ^ 2 := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have e : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hχ : ∀ a b j : ZMod m, ZMod.stdAddChar (a * j) * conj (ZMod.stdAddChar (b * j)) =
      ZMod.stdAddChar (j * (a - b)) := by
    intro a b j
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h1 : ∀ j : ZMod m, ((‖𝔼 a, u a * ZMod.stdAddChar (a * j)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 a, 𝔼 b, u a * conj (u b) * ZMod.stdAddChar (j * (a - b)) := by
    intro j
    rw [e, conj_expect, Finset.expect_mul_expect]
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
    rw [map_mul (starRingEnd ℂ), ← hχ]
    ring
  have h2 : ∀ a : ZMod m, ∑ j : ZMod m, 𝔼 b, u a * conj (u b) * ZMod.stdAddChar (j * (a - b)) =
      u a * conj (u a) := by
    intro a
    rw [← Finset.expect_sum_comm]
    simp only [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m),
      ZMod.card]
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, Finset.sum_eq_single a]
    · split_ifs with hab
      · exact mul_div_cancel_right₀ _ hm
      · exact absurd (sub_self a) hab
    · intro b _ hb
      split_ifs with hab
      · exact absurd (sub_eq_zero.1 hab) (Ne.symm hb)
      · rw [Nat.cast_zero, mul_zero]
    · intro ha
      exact absurd (mem_univ a) ha
  have h3 : ((∑ j : ZMod m, ‖𝔼 a, u a * ZMod.stdAddChar (a * j)‖ ^ 2 : ℝ) : ℂ) =
      ((𝔼 a, ‖u a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_expect]
    simp only [h1]
    simp only [e]
    rw [← Finset.expect_sum_comm]
    exact Finset.expect_congr rfl fun a _ => h2 a
  exact Complex.ofReal_injective h3

theorem norm_expect_stdAddChar_mul_le (m : ℕ) [NeZero m] (u : ZMod m → ℂ)
    (v : ZMod (m + 1) → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ b, ‖v b‖ ≤ 1) :
    ‖𝔼 z : ZMod m × ZMod (m + 1), ZMod.stdAddChar (z.1 * (z.2.val : ZMod m)) * u z.1 * v z.2‖ ≤
      Real.sqrt (2 / (m + 1)) := by
  set F : ℕ → ℝ := fun k => ‖𝔼 a, u a * ZMod.stdAddChar (a * (k : ZMod m))‖ ^ 2 with hF
  have h1 : 𝔼 z : ZMod m × ZMod (m + 1),
      ZMod.stdAddChar (z.1 * (z.2.val : ZMod m)) * u z.1 * v z.2 =
        𝔼 b : ZMod (m + 1), v b * 𝔼 a, u a * ZMod.stdAddChar (a * (b.val : ZMod m)) := by
    rw [expect_prod_type, Finset.expect_comm]
    refine Finset.expect_congr rfl fun b _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun a _ => ?_
    ring
  have h2 : ‖𝔼 b : ZMod (m + 1), v b * 𝔼 a, u a * ZMod.stdAddChar (a * (b.val : ZMod m))‖ ≤
      𝔼 b : ZMod (m + 1), ‖𝔼 a, u a * ZMod.stdAddChar (a * (b.val : ZMod m))‖ :=
    (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun b _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hv b))
  have h3 : ∑ b : ZMod (m + 1), F b.val ≤ 2 := by
    rw [sum_val_eq_sum_range (m + 1) F, Finset.sum_range_succ, ← sum_val_eq_sum_range m F]
    have h4 : ∑ j : ZMod m, F j.val = 𝔼 a, ‖u a‖ ^ 2 := by
      simp only [hF, ZMod.natCast_zmod_val]
      exact sum_norm_expect_mul_stdAddChar_sq m u
    have h5 : F m ≤ 1 := by
      simp only [hF, ZMod.natCast_self, mul_zero, AddChar.map_zero_eq_one, mul_one]
      exact pow_le_one₀ (norm_nonneg _) (norm_expect_le_one u hu)
    have h6 := expect_norm_sq_le_one u hu
    linarith
  have h7 : 𝔼 b : ZMod (m + 1), ‖𝔼 a, u a * ZMod.stdAddChar (a * (b.val : ZMod m))‖ ^ 2 ≤
      2 / (m + 1) := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_right h3 (by positivity)
  rw [h1]
  refine Real.le_sqrt_of_sq_le ?_
  calc _ ≤ (𝔼 b : ZMod (m + 1), ‖𝔼 a, u a * ZMod.stdAddChar (a * (b.val : ZMod m))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ _ := sq_expect_le_expect_sq _
    _ ≤ _ := h7

end

end B0069
