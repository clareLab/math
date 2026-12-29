module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0190

noncomputable section

def levelDimension (a b M j : ℕ) := a ^ j * b ^ (M - j)

theorem levelDimension_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (M j : ℕ) :
    0 < levelDimension a b M j := Nat.mul_pos (pow_pos ha _) (pow_pos hb _)

theorem levelDimension_balance (a b : ℕ) {M j : ℕ} (hj : j < M) :
    a * levelDimension a b M j = b * levelDimension a b M (j + 1) := by
  unfold levelDimension
  rw [show M - j = M - (j + 1) + 1 by omega, pow_succ, pow_succ]
  ring

def balancedLevelEquiv (a b : ℕ) {M j : ℕ} (hj : j < M) :
    Fin a × Fin (levelDimension a b M j) ≃ Fin b × Fin (levelDimension a b M (j + 1)) :=
  Fintype.equivOfCardEq (by simpa using levelDimension_balance a b hj)

theorem levelDenominator_eq {a b m n M j : ℕ} (hb : 0 < b) (he : a * n = b * m) (hj : j < M) :
    m * ((M + 1) * levelDimension a b M j) =
      n * ((M + 1) * levelDimension a b M (j + 1)) := by
  apply Nat.eq_of_mul_eq_mul_left hb
  calc
    _ = b * m * ((M + 1) * levelDimension a b M j) := by ring
    _ = n * (M + 1) * (a * levelDimension a b M j) := by rw [← he]; ring
    _ = _ := by rw [levelDimension_balance a b hj]; ring

theorem exists_common_multiplicity {ι : Type*} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ (D : ℕ) (c : ι → ℕ), 0 < D ∧ (∀ i, 0 < c i) ∧ (∀ i, d i * c i = D) ∧
      ∀ i j, d i = d j → c i = c j := by
  classical
  let D := ∏ i, d i
  have hp : 0 < D := Finset.prod_pos fun i _ => hd i
  have he (i) : d i * (D / d i) = D :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem d (Finset.mem_univ _))
  refine ⟨D, fun i => D / d i, hp, fun i => ?_, he, fun i j h => by simp [h]⟩
  exact Nat.pos_of_mul_pos_left (show 0 < d i * (D / d i) by rwa [he])

theorem level_cardinality {a b M D : ℕ} (c : Fin (M + 1) → ℕ)
    (h : ∀ j, (M + 1) * levelDimension a b M j.val * c j = D) :
    (M + 1) * (∑ j, levelDimension a b M j.val * c j) = (M + 1) * D := by
  rw [Finset.mul_sum]
  simp only [← mul_assoc, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id]

end

end B0190
