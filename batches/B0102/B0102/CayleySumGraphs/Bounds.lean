module

public import B0102.CayleySumGraphs.EditCost
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

@[expose] public section

namespace B0102.CayleySumGraphs

open Finset B0035.Statements B0102.BranchAndBound

theorem iInf_mismatchCount {n : ℕ} (A B : ℕ → ℕ → Bool) (c : ℕ)
    (hlow : ∀ π : Equiv.Perm (Fin n), c ≤ mismatchCount A B π) (ρ : Equiv.Perm (Fin n))
    (hρ : mismatchCount A B ρ = c) :
    (⨅ π : Equiv.Perm (Fin n), (mismatchCount A B π : ℝ)) = c := by
  have : Nonempty (Equiv.Perm (Fin n)) := ⟨1⟩
  refine le_antisymm ?_ (le_ciInf fun π => by exact_mod_cast hlow π)
  have h := ciInf_le (Set.finite_range fun π : Equiv.Perm (Fin n) =>
    (mismatchCount A B π : ℝ)).bddBelow ρ
  rw [hρ] at h
  exact h

theorem lower_of_parity {n : ℕ} (A B : ℕ → ℕ → Bool) (hA : ∀ x y, A x y = A y x)
    (hB : ∀ x y, B x y = B y x) (hA0 : ∀ x, A x x = false) (bound total : ℕ)
    (hlow : ∀ π : Equiv.Perm (Fin n), bound < mismatchCount A B π)
    (htotal : (∑ x : Fin n, ∑ y : Fin n, if A x y then 1 else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if B u v then 1 else 0) = total)
    (π : Equiv.Perm (Fin n)) : bound < mismatchCount A B π ∧
      mismatchCount A B π % 4 = total % 4 := by
  refine ⟨hlow π, ?_⟩
  rw [mismatchCount_mod_four A B hA hB hA0 π, htotal]

end B0102.CayleySumGraphs
