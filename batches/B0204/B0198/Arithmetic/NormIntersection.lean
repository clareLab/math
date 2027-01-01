module

public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Positivity

public section

namespace B0198.Arithmetic

open Subgroup

theorem normIntersection {G : Type*} [CommGroup G] {U N H : Subgroup G}
    (hu : U ≤ H) (hn : U ≤ N) (m : ℕ) (hm : 0 < m)
    (hi : U.relIndex H = 2 ^ (m - 1)) (hb : (N ⊔ H).index ≤ 2)
    (hl : 2 ^ m ≤ N.index) :
    N ⊓ H = U ∧ N.index = 2 ^ m ∧ (N ⊔ H).index = 2 := by
  have he := relIndex_mul_index (show N ≤ N ⊔ H from le_sup_left)
  rw [relIndex_sup_left] at he
  have ht := relIndex_mul_relIndex U (N ⊓ H) H (le_inf hn hu) inf_le_right
  rw [inf_relIndex_right, hi] at ht
  have hp := Nat.pos_of_mul_pos_right (show 0 < U.relIndex (N ⊓ H) * N.relIndex H by
    rw [ht]; positivity)
  have he' : N.relIndex H ≤ 2 ^ (m - 1) := by
    rw [← ht]
    exact Nat.le_mul_of_pos_left _ hp
  have hs : 2 ^ m = 2 ^ (m - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have h₁ : N.index = 2 ^ m :=
    le_antisymm (by rw [← he, hs]; exact Nat.mul_le_mul he' hb) hl
  have h₂ : (N ⊔ H).index = 2 := by
    by_contra hn'
    have h₃ : N.index ≤ 2 ^ (m - 1) := by
      rw [← he]
      exact (Nat.mul_le_mul he' (show (N ⊔ H).index ≤ 1 by omega)).trans (by simp)
    rw [h₁, hs] at h₃
    have : 0 < 2 ^ (m - 1) := by positivity
    omega
  rw [h₁, hs, h₂] at he
  have he'' := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) he
  rw [he''] at ht
  have h₄ : U.relIndex (N ⊓ H) = 1 :=
    Nat.eq_of_mul_eq_mul_right (by positivity) (ht.trans (one_mul _).symm)
  exact ⟨le_antisymm (relIndex_eq_one.mp h₄) (le_inf hn hu), h₁, h₂⟩

end B0198.Arithmetic
