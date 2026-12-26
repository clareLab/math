module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0138

open Finset

variable {A B : Type*} [Fintype A] [Fintype B]

theorem card_filter_prod_eq_sum (R : A → B → Prop) [∀ a b, Decidable (R a b)] :
    #(univ.filter fun p : A × B => R p.1 p.2) = ∑ b, #(univ.filter fun a => R a b) := by
  rw [card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  exact sum_congr rfl fun b _ => (card_filter _ _).symm

theorem card_filter_pi_prod_eq_sum (R : A → B → Prop) [∀ a b, Decidable (R a b)] (l : ℕ) :
    #(univ.filter fun p : (Fin l → A) × B => ∀ i, R (p.1 i) p.2) =
      ∑ b, #(univ.filter fun a => R a b) ^ l := by
  rw [card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← card_filter]
  have h : (univ.filter fun f : Fin l → A => ∀ i, R (f i) b) =
      Fintype.piFinset fun _ => univ.filter fun a => R a b := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

theorem pow_le_ratio_pi [Nonempty B] (R : A → B → Prop) [∀ a b, Decidable (R a b)] (l : ℕ) :
    ((#(univ.filter fun p : A × B => R p.1 p.2) : ℝ) /
        ((Fintype.card A : ℝ) * Fintype.card B)) ^ (l + 1) ≤
      (#(univ.filter fun p : (Fin (l + 1) → A) × B => ∀ i, R (p.1 i) p.2) : ℝ) /
        ((Fintype.card A : ℝ) ^ (l + 1) * Fintype.card B) := by
  rw [card_filter_prod_eq_sum, card_filter_pi_prod_eq_sum]
  push_cast
  set c : B → ℝ := fun b => (#(univ.filter fun a => R a b) : ℝ) with hc
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rcases (Nat.eq_zero_or_pos (Fintype.card A)) with hA | hA
  · simp [hA]
  have hA' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have hJ : (∑ b, c b) ^ (l + 1) ≤ (Fintype.card B : ℝ) ^ l * ∑ b, c b ^ (l + 1) := by
    have h := pow_sum_le_card_mul_sum_pow (s := (univ : Finset B)) (f := c)
      (fun b _ => Nat.cast_nonneg _) l
    rwa [card_univ] at h
  rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∑ b, c b) ^ (l + 1) * ((Fintype.card A : ℝ) ^ (l + 1) * Fintype.card B) ≤
        ((Fintype.card B : ℝ) ^ l * ∑ b, c b ^ (l + 1)) *
          ((Fintype.card A : ℝ) ^ (l + 1) * Fintype.card B) := by gcongr
    _ = (∑ b, c b ^ (l + 1)) *
          ((Fintype.card A : ℝ) ^ (l + 1) * (Fintype.card B : ℝ) ^ (l + 1)) := by ring

theorem card_filter_triple_ratio_le {W : Type*} [Fintype W] [Nonempty W]
    (Φ : W → W → W → Prop) [∀ x y z, Decidable (Φ x y z)] (l : ℕ) :
    ((#(univ.filter fun p : W × W × W => Φ p.1 p.2.1 p.2.2) : ℝ) /
        (Fintype.card W : ℝ) ^ 3) ^ ((l + 1) ^ 3) ≤
      (#(univ.filter fun p : (Fin (l + 1) → W) × (Fin (l + 1) → W) × (Fin (l + 1) → W) =>
          ∀ a b d, Φ (p.1 a) (p.2.1 b) (p.2.2 d)) : ℝ) /
        ((Fintype.card W : ℝ) ^ (l + 1)) ^ 3 := by
  have h3 := pow_le_ratio_pi (A := W) (B := W × W) (fun z p => Φ p.1 p.2 z) l
  have h2 := pow_le_ratio_pi (A := W) (B := W × (Fin (l + 1) → W))
    (fun y p => ∀ d, Φ p.1 y (p.2 d)) l
  have h1 := pow_le_ratio_pi (A := W) (B := (Fin (l + 1) → W) × (Fin (l + 1) → W))
    (fun x p => ∀ b d, Φ x (p.1 b) (p.2 d)) l
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow] at h1 h2 h3
  set N : ℝ := (Fintype.card W : ℝ) with hN
  have e3 : #(univ.filter fun p : W × W × W => Φ p.1 p.2.1 p.2.2) =
      #(univ.filter fun p : W × W × W => Φ p.2.1 p.2.2 p.1) := by
    refine card_equiv ⟨fun p => (p.2.2, p.1, p.2.1), fun p => (p.2.1, p.2.2, p.1),
      fun _ => rfl, fun _ => rfl⟩ fun p => ?_
    simp
  have e2 : #(univ.filter fun p : (Fin (l + 1) → W) × W × W => ∀ i, Φ p.2.1 p.2.2 (p.1 i)) =
      #(univ.filter fun p : W × W × (Fin (l + 1) → W) => ∀ d, Φ p.2.1 p.1 (p.2.2 d)) := by
    refine card_equiv ⟨fun p => (p.2.2, p.2.1, p.1), fun p => (p.2.2, p.2.1, p.1),
      fun _ => rfl, fun _ => rfl⟩ fun p => ?_
    simp
  have e1 : #(univ.filter fun p : (Fin (l + 1) → W) × W × (Fin (l + 1) → W) =>
        ∀ i, ∀ d, Φ p.2.1 (p.1 i) (p.2.2 d)) =
      #(univ.filter fun p : W × (Fin (l + 1) → W) × (Fin (l + 1) → W) =>
        ∀ b d, Φ p.1 (p.2.1 b) (p.2.2 d)) := by
    refine card_equiv ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2),
      fun _ => rfl, fun _ => rfl⟩ fun p => ?_
    simp
  rw [← e3] at h3
  rw [← e2] at h2
  rw [← e1] at h1
  set x3 := (#(univ.filter fun p : W × W × W => Φ p.1 p.2.1 p.2.2) : ℝ)
  set x2 := (#(univ.filter fun p : (Fin (l + 1) → W) × W × W =>
    ∀ i, Φ p.2.1 p.2.2 (p.1 i)) : ℝ)
  set x1 := (#(univ.filter fun p : (Fin (l + 1) → W) × W × (Fin (l + 1) → W) =>
    ∀ i, ∀ d, Φ p.2.1 (p.1 i) (p.2.2 d)) : ℝ)
  have hx3 : x3 / N ^ 3 = x3 / (N * (N * N)) := by ring
  have hx2 : x2 / (N ^ (l + 1) * (N * N)) = x2 / (N * (N * N ^ (l + 1))) := by ring
  have hx1 : x1 / (N ^ (l + 1) * (N * N ^ (l + 1))) =
      x1 / (N * (N ^ (l + 1) * N ^ (l + 1))) := by ring
  have hx0 : ∀ x : ℝ, x / (N ^ (l + 1) * (N ^ (l + 1) * N ^ (l + 1))) =
      x / (N ^ (l + 1)) ^ 3 := fun x => by ring
  have k3 : (x3 / N ^ 3) ^ (l + 1) ≤ x2 / (N * (N * N ^ (l + 1))) := by
    rw [hx3, ← hx2]
    exact h3
  have k2 : (x2 / (N * (N * N ^ (l + 1)))) ^ (l + 1) ≤
      x1 / (N * (N ^ (l + 1) * N ^ (l + 1))) := by
    rw [← hx1]
    exact h2
  have k1 := h1
  rw [hx0] at k1
  have hpos3 : 0 ≤ x3 / N ^ 3 := by positivity
  calc (x3 / N ^ 3) ^ ((l + 1) ^ 3) = (((x3 / N ^ 3) ^ (l + 1)) ^ (l + 1)) ^ (l + 1) := by
        rw [← pow_mul, ← pow_mul]
        ring_nf
    _ ≤ ((x2 / (N * (N * N ^ (l + 1)))) ^ (l + 1)) ^ (l + 1) := by gcongr
    _ ≤ (x1 / (N * (N ^ (l + 1) * N ^ (l + 1)))) ^ (l + 1) := by gcongr
    _ ≤ _ := k1

end B0138
