module

public import B0160.Prism.Pointwise
public import B0160.GroupAverage
public import B0160.Statements.Main
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0160

open Statements

universe u v w w'

theorem pointwise_image_finite_abelian :
    ∀ (A : Type u) [AddCommGroup A] [Fintype A] (S : Type v) [CommRing S] [IsLocalRing S]
      [Finite S], IsUnit (Fintype.card A : S) →
      ∀ (m : Type w) (n : Type w') [Fintype m] [Fintype n] (F : A → Matrix m n S) (a : A),
        (Fintype.card A : ℝ) ^ 2 * logImage (F a) ≤
          24 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) +
            Fintype.card A * ∑ x, logImage (F (x + a) - F x - F a) := by
  intro A _ _ S _ _ _ hA m n _ _ F a
  exact card_sq_mul_logImage_le hA F a

theorem average_image_finite_abelian :
    ∀ (A : Type u) [AddCommGroup A] [Fintype A] (S : Type v) [CommRing S] [IsLocalRing S]
      [Finite S], IsUnit (Fintype.card A : S) →
      ∀ (m : Type w) (n : Type w') [Fintype m] [Fintype n] (F : A → Matrix m n S),
        (Fintype.card A : ℝ) * ∑ x, logImage (F x) ≤
          25 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) := by
  intro A _ _ S _ _ _ hA m n _ _ F
  have hS : ∑ a, ∑ x, logImage (F (x + a) - F x - F a) =
      ∑ x, ∑ y, logImage (F (x + y) - F x - F y) :=
    Finset.sum_comm
  have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hpos
  calc (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) * ∑ x, logImage (F x)) =
        ∑ a, (Fintype.card A : ℝ) ^ 2 * logImage (F a) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ ∑ a, (24 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) +
          Fintype.card A * ∑ x, logImage (F (x + a) - F x - F a)) :=
        Finset.sum_le_sum fun a _ => pointwise_image_finite_abelian A S hA m n F a
    _ = (Fintype.card A : ℝ) * (25 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, hS]
        ring

theorem pow_val_one {G : Type*} [Monoid G] {x : G} {m : ℕ} [NeZero m] (hx : x ^ m = 1) :
    x ^ (1 : ZMod m).val = x := by
  rcases Nat.lt_or_ge 1 m with h | h
  · rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h, pow_one]
  · obtain rfl : m = 1 := by have := NeZero.pos m; omega
    rw [ZMod.val_one_eq_one_mod, Nat.mod_one, pow_zero, ← hx, pow_one]

theorem uniform_image_finite_order :
    ∀ (G : Type u) [Group G] (S : Type v) [CommRing S] [IsLocalRing S] [Finite S]
      (m : Type w) (n : Type w') [Fintype m] [Fintype n] (F : G → Matrix m n S) (r : ℝ),
      (∀ x y, logImage (F (x * y) - F x - F y) ≤ r) →
        ∀ (x : G) (k : ℕ), 0 < k → x ^ k = 1 → IsUnit (k : S) → logImage (F x) ≤ 25 * r := by
  intro G _ S _ _ _ m n _ _ F r hF x k hk hxk hkS
  have : NeZero k := ⟨hk.ne'⟩
  have key := card_sq_mul_logImage_le (A := ZMod k) (S := S) (by rwa [ZMod.card])
    (fun j => F (x ^ j.val)) 1
  rw [pow_val_one hxk, ZMod.card] at key
  have hd : ∀ i j : ZMod k, logImage (defect (fun j => F (x ^ j.val)) i j) ≤ r := fun i j => by
    simp only [defect]
    rw [B0074.pow_val_add hxk]
    exact hF _ _
  have hX : ∑ i : ZMod k, ∑ j : ZMod k, logImage (defect (fun j => F (x ^ j.val)) i j) ≤
      k * (k * r) := by
    calc _ ≤ ∑ _i : ZMod k, ∑ _j : ZMod k, r :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hd i j
      _ = k * (k * r) := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hY : ∑ i : ZMod k, logImage (defect (fun j => F (x ^ j.val)) i 1) ≤ k * r := by
    calc _ ≤ ∑ _i : ZMod k, r := Finset.sum_le_sum fun i _ => hd i 1
      _ = k * r := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (k : ℝ) ^ 2 * logImage (F x) ≤ (k : ℝ) ^ 2 * (25 * r) := by
    calc (k : ℝ) ^ 2 * logImage (F x) ≤ _ := key
      _ ≤ 24 * (k * (k * r)) + k * (k * r) :=
          add_le_add (by linarith) (mul_le_mul_of_nonneg_left hY hk0.le)
      _ = (k : ℝ) ^ 2 * (25 * r) := by ring
  exact le_of_mul_le_mul_left h1 (pow_pos hk0 2)

theorem average_image_finite_groups :
    ∀ (G : Type u) [Group G] [Fintype G] (S : Type v) [CommRing S] [IsLocalRing S] [Finite S],
      IsUnit (Fintype.card G : S) →
      ∀ (m : Type w) (n : Type w') [Fintype m] [Fintype n] (F : G → Matrix m n S),
        (Fintype.card G : ℝ) * ∑ x, logImage (F x) ≤
          153 * ∑ x, ∑ y, logImage (F (x * y) - F x - F y) := by
  intro G _ _ S _ _ _ hG m n _ _ F
  have h := card_mul_sum_le_of_uniform (fun T : Matrix m n S => logImage T) logImage_add_le
    logImage_neg 25 F fun B r _ hB h =>
      uniform_image_finite_order G S m n B r hB h (Fintype.card G) Fintype.card_pos
        pow_card_eq_one hG
  exact h.trans (le_of_eq (by norm_num))

end B0160
