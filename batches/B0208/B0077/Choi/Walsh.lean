module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace B0077

open Finset
open scoped symmDiff

section Card

variable {α : Type*} [DecidableEq α]

theorem card_symmDiff_add_card_inter (X Y : Finset α) :
    (X ∆ Y).card + (X ∩ Y).card = (X ∪ Y).card := by
  rw [symmDiff_eq_sup_sdiff_inf]
  exact card_sdiff_add_card_eq_card inter_subset_union

theorem card_symmDiff_add_two_mul (X Y : Finset α) :
    (X ∆ Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  have h1 := card_symmDiff_add_card_inter X Y
  have h2 := card_union_add_card_inter X Y
  omega

theorem card_symmDiff_le (X Y : Finset α) : (X ∆ Y).card ≤ X.card + Y.card := by
  have h := card_symmDiff_add_two_mul X Y
  omega

end Card

variable {n : ℕ}

theorem sum_compl_eq {M : Type*} [AddCommMonoid M] (f : Finset (Fin n) → M) :
    ∑ I, f Iᶜ = ∑ I, f I :=
  Fintype.sum_bijective (fun I => Iᶜ) compl_involutive.bijective _ _ fun _ => rfl

theorem sum_symmDiff_eq {M : Type*} [AddCommMonoid M] (f : Finset (Fin n) → M)
    (K : Finset (Fin n)) : ∑ I, f (I ∆ K) = ∑ I, f I :=
  Fintype.sum_bijective (fun I => I ∆ K)
    (Function.Involutive.bijective fun I => symmDiff_symmDiff_cancel_right K I) _ _ fun _ => rfl

theorem sum_const_finset (c : ℝ) : ∑ _I : Finset (Fin n), c = 2 ^ n * c := by
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem inter_symmDiff_eq {α : Type*} [DecidableEq α] (S X Y : Finset α) :
    S ∩ (X ∆ Y) = (S ∩ X) ∆ (S ∩ Y) :=
  inf_symmDiff_distrib_left S X Y

def walsh (S X : Finset (Fin n)) : ℝ := (-1) ^ (S ∩ X).card

def boolSign (b : Bool) : ℝ := if b then -1 else 1

theorem neg_one_pow_eq_boolSign (k : ℕ) : ((-1 : ℝ)) ^ k = boolSign (decide (Odd k)) := by
  rcases Nat.even_or_odd k with h | h
  · have h' : ¬ Odd k := Nat.not_odd_iff_even.mpr h
    rw [h.neg_one_pow]
    simp [boolSign, h']
  · rw [h.neg_one_pow]
    simp [boolSign, h]

theorem walsh_eq_boolSign (S X : Finset (Fin n)) :
    walsh S X = boolSign (decide (Odd (S ∩ X).card)) :=
  neg_one_pow_eq_boolSign _

theorem boolSign_mul_boolSign (a b : Bool) :
    boolSign a * boolSign b = 1 - 2 * (if a ≠ b then 1 else 0) := by
  cases a <;> cases b <;> norm_num [boolSign]

theorem boolSign_mul_boolSign_mul_boolSign (a b c : Bool) :
    boolSign a * boolSign b * boolSign c = 1 - 2 * (if c ≠ xor a b then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> norm_num [boolSign]

theorem boolSign_sq (a : Bool) : boolSign a ^ 2 = 1 := by
  cases a <;> norm_num [boolSign]

theorem walsh_comm (S X : Finset (Fin n)) : walsh S X = walsh X S := by
  unfold walsh
  rw [inter_comm]

theorem walsh_symmDiff (S X Y : Finset (Fin n)) : walsh S (X ∆ Y) = walsh S X * walsh S Y := by
  unfold walsh
  rw [inter_symmDiff_eq, ← pow_add, ← card_symmDiff_add_two_mul (S ∩ X) (S ∩ Y), pow_add,
    pow_mul]
  norm_num

theorem walsh_empty (X : Finset (Fin n)) : walsh ∅ X = 1 := by
  simp [walsh]

theorem sum_walsh (U : Finset (Fin n)) : ∑ X, walsh U X = if U = ∅ then 2 ^ n else 0 := by
  split_ifs with hU
  · subst hU
    simp only [walsh_empty]
    exact (sum_const_finset 1).trans (mul_one _)
  · obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hU
    have h1 : walsh U {u} = -1 := by
      unfold walsh
      rw [inter_singleton_of_mem hu, card_singleton, pow_one]
    have h2 : ∑ X, walsh U X = ∑ X, walsh U (X ∆ {u}) := (sum_symmDiff_eq (walsh U) {u}).symm
    simp only [walsh_symmDiff, h1, mul_neg, mul_one, sum_neg_distrib] at h2
    linarith

theorem sum_walsh_mul_walsh (X Y : Finset (Fin n)) :
    ∑ S, walsh S X * walsh S Y = if X = Y then 2 ^ n else 0 := by
  have h : ∀ S, walsh S X * walsh S Y = walsh (X ∆ Y) S := fun S => by
    rw [← walsh_symmDiff, walsh_comm]
  rw [sum_congr rfl fun S _ => h S, sum_walsh]
  by_cases hXY : X = Y
  · subst hXY
    simp
  · have h' : X ∆ Y ≠ ∅ := fun h' => hXY (symmDiff_eq_empty.mp h')
    simp [hXY, h']

noncomputable def walshCoeff (g : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ X, g X * walsh S X

theorem walsh_inversion (g : Finset (Fin n) → ℝ) (Y : Finset (Fin n)) :
    ∑ S, walshCoeff g S * walsh S Y = 2 ^ n * g Y := by
  have h : ∀ S, walshCoeff g S * walsh S Y = ∑ X, g X * (walsh S X * walsh S Y) := fun S => by
    unfold walshCoeff
    rw [sum_mul]
    exact sum_congr rfl fun X _ => by ring
  rw [sum_congr rfl fun S _ => h S, sum_comm]
  have h2 : ∀ X, ∑ S, g X * (walsh S X * walsh S Y) = g X * (if X = Y then 2 ^ n else 0) :=
    fun X => by rw [← mul_sum, sum_walsh_mul_walsh]
  rw [sum_congr rfl fun X _ => h2 X]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

theorem walsh_parseval (g : Finset (Fin n) → ℝ) :
    ∑ S, walshCoeff g S ^ 2 = 2 ^ n * ∑ X, g X ^ 2 := by
  have h : ∀ S, walshCoeff g S ^ 2 = ∑ X, g X * (walshCoeff g S * walsh S X) := by
    intro S
    rw [sq]
    show walshCoeff g S * (∑ X, g X * walsh S X) = _
    rw [mul_sum]
    exact sum_congr rfl fun X _ => by ring
  rw [sum_congr rfl fun S _ => h S, sum_comm]
  have h2 : ∀ X, ∑ S, g X * (walshCoeff g S * walsh S X) = g X * (2 ^ n * g X) :=
    fun X => by rw [← mul_sum, walsh_inversion]
  rw [sum_congr rfl fun X _ => h2 X, mul_sum]
  exact sum_congr rfl fun X _ => by ring

theorem walsh_triple (g : Finset (Fin n) → ℝ) :
    2 ^ n * ∑ X, ∑ Y, g X * g Y * g (X ∆ Y) = ∑ S, walshCoeff g S ^ 3 := by
  have h : ∀ X Y, 2 ^ n * (g X * g Y * g (X ∆ Y)) =
      ∑ S, walshCoeff g S * (g X * walsh S X) * (g Y * walsh S Y) := by
    intro X Y
    calc 2 ^ n * (g X * g Y * g (X ∆ Y)) = g X * g Y * (2 ^ n * g (X ∆ Y)) := by ring
      _ = g X * g Y * ∑ S, walshCoeff g S * walsh S (X ∆ Y) := by rw [walsh_inversion]
      _ = ∑ S, walshCoeff g S * (g X * walsh S X) * (g Y * walsh S Y) := by
        rw [mul_sum]
        exact sum_congr rfl fun S _ => by rw [walsh_symmDiff]; ring
  have h1 : 2 ^ n * ∑ X, ∑ Y, g X * g Y * g (X ∆ Y) =
      ∑ X, ∑ Y, ∑ S, walshCoeff g S * (g X * walsh S X) * (g Y * walsh S Y) := by
    rw [mul_sum]
    refine sum_congr rfl fun X _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun Y _ => h X Y
  rw [h1, sum_congr rfl fun X _ => sum_comm, sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have h3 : ∀ X, ∑ Y, walshCoeff g S * (g X * walsh S X) * (g Y * walsh S Y) =
      walshCoeff g S * (g X * walsh S X) * walshCoeff g S := fun X => by
    rw [← mul_sum]
    rfl
  rw [sum_congr rfl fun X _ => h3 X, ← sum_mul, ← mul_sum]
  show walshCoeff g S * walshCoeff g S * walshCoeff g S = walshCoeff g S ^ 3
  ring

theorem exists_parity_close (f : Finset (Fin n) → Bool) : ∃ S : Finset (Fin n),
    (2 ^ n : ℝ) * (#{X | f X ≠ decide (Odd (S ∩ X).card)} : ℕ) ≤
      (#{p : Finset (Fin n) × Finset (Fin n) | f (p.1 ∆ p.2) ≠ xor (f p.1) (f p.2)} : ℕ) := by
  obtain ⟨g, hg⟩ : ∃ g : Finset (Fin n) → ℝ, ∀ X, g X = boolSign (f X) := ⟨_, fun _ => rfl⟩
  obtain ⟨S, -, hS⟩ := exists_max_image univ (walshCoeff g) univ_nonempty
  refine ⟨S, ?_⟩
  have hA : (0 : ℝ) < 2 ^ n := by positivity
  have hfS : walshCoeff g S =
      2 ^ n - 2 * ((#{X | f X ≠ decide (Odd (S ∩ X).card)} : ℕ) : ℝ) := by
    have h1 : ∀ X, g X * walsh S X =
        1 - 2 * (if f X ≠ decide (Odd (S ∩ X).card) then 1 else 0) :=
      fun X => by rw [hg, walsh_eq_boolSign, boolSign_mul_boolSign]
    unfold walshCoeff
    rw [sum_congr rfl fun X _ => h1 X, sum_sub_distrib, ← mul_sum, sum_boole,
      sum_const_finset, mul_one]
  have hg2 : ∑ X, g X ^ 2 = 2 ^ n := by
    simp only [hg, boolSign_sq]
    exact (sum_const_finset 1).trans (mul_one _)
  have htr : ∑ X, ∑ Y, g X * g Y * g (X ∆ Y) = 2 ^ n * 2 ^ n -
      2 * ((#{p : Finset (Fin n) × Finset (Fin n) | f (p.1 ∆ p.2) ≠ xor (f p.1) (f p.2)} : ℕ) :
        ℝ) := by
    have h1 : ∀ X Y, g X * g Y * g (X ∆ Y) =
        1 - 2 * (if f (X ∆ Y) ≠ xor (f X) (f Y) then 1 else 0) :=
      fun X Y => by rw [hg, hg, hg, boolSign_mul_boolSign_mul_boolSign]
    rw [← sum_boole, Fintype.sum_prod_type]
    simp only [h1, sum_sub_distrib, ← mul_sum, sum_const_finset, mul_one]
  have hcube : ∑ S', walshCoeff g S' ^ 3 ≤ walshCoeff g S * ∑ S', walshCoeff g S' ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun S' _ => ?_
    have h1 := hS S' (mem_univ _)
    have h2 : 0 ≤ walshCoeff g S' ^ 2 := sq_nonneg _
    calc walshCoeff g S' ^ 3 = walshCoeff g S' * walshCoeff g S' ^ 2 := by ring
      _ ≤ walshCoeff g S * walshCoeff g S' ^ 2 := mul_le_mul_of_nonneg_right h1 h2
  rw [← walsh_triple, walsh_parseval, hg2, htr, hfS] at hcube
  have key : 2 ^ n * (2 ^ n * ((#{X | f X ≠ decide (Odd (S ∩ X).card)} : ℕ) : ℝ)) ≤
      2 ^ n * ((#{p : Finset (Fin n) × Finset (Fin n) | f (p.1 ∆ p.2) ≠ xor (f p.1) (f p.2)} :
        ℕ) : ℝ) := by
    nlinarith
  exact le_of_mul_le_mul_left key hA

end B0077
