module

public import B0065.Upper.Neighborhood
public import B0065.Upper.Cover
public import B0065.Upper.Torsion
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0065

open Finset B0041 B0041.Statements B0065.Statements

theorem sum_generatorOrder (m : ℕ) {l : ℕ} (q : Fin l → ℕ) :
    ∑ k, generatorOrder m q k = ∑ ν, q ν := by
  rw [Fin.sum_univ_add]
  simp [generatorOrder_castAdd, generatorOrder_natAdd]

def rankConst (m l : ℕ) (q : Fin l → ℕ) : ℕ :=
  2 ^ m * ((1 + (m + l) * ∑ ν, q ν) ^ m * (4 * (2 * rankBound (m + l) m (∏ ν, q ν)) ^ m) +
    (m + l) ^ m * ((m + l) ^ 2 + l) ^ (m - 1))

theorem pow_le_of_bounds {m D l n F E Eσ B T R S : ℕ} (hm : 2 ≤ m)
    (hσE : Eσ ^ m ≤ (2 * R) ^ m * n ^ (m - 1) * B) (hBF : B ≤ 4 * F)
    (htE : E ≤ (1 + D * S) * Eσ + D * T) (hTF : T ≤ F) (hFn : F ≤ (D ^ 2 + l) * n) :
    E ^ m ≤ 2 ^ m * ((1 + D * S) ^ m * (4 * (2 * R) ^ m) + D ^ m * (D ^ 2 + l) ^ (m - 1)) *
      n ^ (m - 1) * F := by
  have hEσ : Eσ ^ m ≤ 4 * (2 * R) ^ m * n ^ (m - 1) * F := by
    calc Eσ ^ m ≤ (2 * R) ^ m * n ^ (m - 1) * B := hσE
      _ ≤ (2 * R) ^ m * n ^ (m - 1) * (4 * F) := Nat.mul_le_mul_left _ hBF
      _ = 4 * (2 * R) ^ m * n ^ (m - 1) * F := by ring
  have ha : ((1 + D * S) * Eσ) ^ m ≤ (1 + D * S) ^ m * (4 * (2 * R) ^ m) * n ^ (m - 1) * F := by
    rw [mul_pow]
    calc (1 + D * S) ^ m * Eσ ^ m ≤ (1 + D * S) ^ m * (4 * (2 * R) ^ m * n ^ (m - 1) * F) :=
          Nat.mul_le_mul_left _ hEσ
      _ = (1 + D * S) ^ m * (4 * (2 * R) ^ m) * n ^ (m - 1) * F := by ring
  have hb : (D * T) ^ m ≤ D ^ m * (D ^ 2 + l) ^ (m - 1) * n ^ (m - 1) * F := by
    have e : F ^ m = F ^ (m - 1) * F := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc (D * T) ^ m = D ^ m * T ^ m := mul_pow _ _ _
      _ ≤ D ^ m * F ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTF m)
      _ = D ^ m * (F ^ (m - 1) * F) := by rw [e]
      _ ≤ D ^ m * (((D ^ 2 + l) * n) ^ (m - 1) * F) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hFn _))
      _ = D ^ m * (D ^ 2 + l) ^ (m - 1) * n ^ (m - 1) * F := by rw [mul_pow]; ring
  calc E ^ m ≤ ((1 + D * S) * Eσ + D * T) ^ m := Nat.pow_le_pow_left htE m
    _ ≤ 2 ^ m * (((1 + D * S) * Eσ) ^ m + (D * T) ^ m) :=
        (add_pow_le (Nat.zero_le _) (Nat.zero_le _) m).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.sub_le m 1)))
    _ ≤ 2 ^ m * ((1 + D * S) ^ m * (4 * (2 * R) ^ m) * n ^ (m - 1) * F +
          D ^ m * (D ^ 2 + l) ^ (m - 1) * n ^ (m - 1) * F) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add ha hb)
    _ = 2 ^ m * ((1 + D * S) ^ m * (4 * (2 * R) ^ m) + D ^ m * (D ^ 2 + l) ^ (m - 1)) *
          n ^ (m - 1) * F := by ring

theorem stability_of_two_le {m l : ℕ} (hm : 2 ≤ m) (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) {n : ℕ}
    (s : Fin (m + l) → Equiv.Perm (Fin n)) :
    ∃ t : Fin (m + l) → Equiv.Perm (Fin n), SatisfiesRelations q t ∧
      changeCount s t ^ m ≤ rankConst m l q * n ^ (m - 1) * relatorCount q s := by
  have : NeZero (m + l) := ⟨by omega⟩
  by_cases hF : relatorCount q s = 0
  · refine ⟨s, satisfiesRelations_of_relatorCount q s hF, ?_⟩
    rw [changeCount_self, zero_pow (by omega)]
    exact Nat.zero_le _
  have hB1 : 1 ≤ (defectSet (generatorOrder m q) s).card := by
    by_contra h
    have h0 : defectSet (generatorOrder m q) s = ∅ := card_eq_zero.1 (by omega)
    exact hF (relatorCount_eq_zero_of_defectSet q s h0)
  have hBF := card_defectSet_le_relatorCount q s
  obtain ⟨σ, hσ, hσE⟩ := exists_commuting_of_ball_bound (m := m) (Q := ∏ ν, q ν) hm hB1
    (card_le_univ _) fun L => card_reach_defect_le_defectSet q hq s L
  rw [Fintype.card_fin] at hσE
  obtain ⟨t, ht, hto, htE⟩ := exists_relations_of_commuting (generatorOrder m q) s σ hσ
  rw [sum_generatorOrder, ← torsionCount_eq] at htE
  have hTF : torsionCount q s ≤ relatorCount q s := Nat.le_add_left _ _
  have hFn := relatorCount_le_card q s
  rw [Fintype.card_fin] at hFn
  refine ⟨t, ⟨ht, fun ν => ?_⟩, pow_le_of_bounds hm hσE hBF htE hTF hFn⟩
  have := hto (Fin.natAdd m ν)
  rwa [generatorOrder_natAdd] at this

theorem abelian_group_polynomial_stability : AbelianGroupPolynomialStability :=
  fun m l hm q hq => ⟨rankConst m l q, fun _ s => stability_of_two_le hm q hq s⟩

end B0065
