module

public import B0102.CayleySumGraphs.Bounds
public import B0035.Statements.Main
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace B0102.CayleySumGraphs

open Finset B0035.Statements B0102.BranchAndBound


theorem deltaEd_value (k a c : ℕ)
    (hG : ∀ i j : ZMod (k + 1), (graphG (k + 1) a).Adj i j ↔ adjG (k + 1) a i.val j.val = true)
    (hH : ∀ u v : ZMod (k + 1), (graphH (k + 1) a).Adj u v ↔ adjH (k + 1) a u.val v.val = true)
    (hlow : ∀ π : Equiv.Perm (Fin (k + 1)), c ≤ mismatchCount (adjG (k + 1) a) (adjH (k + 1) a) π)
    (ρ : Equiv.Perm (Fin (k + 1)))
    (hρ : mismatchCount (adjG (k + 1) a) (adjH (k + 1) a) ρ = c) :
    ((k + 1 : ℕ) : ℝ) ^ 2 * deltaEd (graphG (k + 1) a) (graphH (k + 1) a) = c := by
  have hc : ∀ π : ZMod (k + 1) ≃ ZMod (k + 1),
      costPerm (graphG (k + 1) a) (graphH (k + 1) a) π =
        (mismatchCount (adjG (k + 1) a) (adjH (k + 1) a) π : ℝ) :=
    fun π => @costPerm_eq_mismatchCount (k + 1) (graphG (k + 1) a) (graphH (k + 1) a)
      (decAdjG (k + 1) a) (decAdjH (k + 1) a) _ _ hG hH π
  have he : (⨅ π : ZMod (k + 1) ≃ ZMod (k + 1),
      costPerm (graphG (k + 1) a) (graphH (k + 1) a) π) = c := by
    rw [iInf_congr hc]
    exact iInf_mismatchCount _ _ c hlow ρ hρ
  unfold deltaEd
  rw [he, ZMod.card]
  have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

end B0102.CayleySumGraphs
