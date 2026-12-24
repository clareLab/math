module

public import B0102.CayleySumGraphs.Value
public import B0102.Certificates.N26.Roots
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0102.CayleySumGraphs

open Finset B0035.Statements B0102.BranchAndBound

theorem adjG_26 : ∀ i j : ZMod 26, (graphG 26 9).Adj i j ↔ adjG 26 9 i.val j.val = true := by
  decide +kernel

theorem adjH_26 : ∀ u v : ZMod 26, (graphH 26 9).Adj u v ↔ adjH 26 9 u.val v.val = true := by
  decide +kernel

def symmetries26 : List (Equiv.Perm (Fin 26)) :=
  [Equiv.refl _, Equiv.addRight 13, Equiv.subLeft 4, (Equiv.addRight 13).trans (Equiv.subLeft 4)]

theorem symmetries26_aut :
    ∀ σ ∈ symmetries26, ∀ u v : Fin 26, adjH 26 9 (σ u) (σ v) = adjH 26 9 u v := by
  decide +kernel

theorem symmetries26_cover :
    ∀ y : Fin 26, ∃ σ ∈ symmetries26, ((σ y : Fin 26) : ℕ) ∈ [0, 1, 2, 5, 6, 7, 8] := by
  decide +kernel

theorem total_26 : (∑ x : Fin 26, ∑ y : Fin 26, if adjG 26 9 x y then 1 else 0) +
    (∑ u : Fin 26, ∑ v : Fin 26, if adjH 26 9 u v then 1 else 0) = 450 := by
  decide +kernel

def witnessList26 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25,
    17]

noncomputable def witness26 : Equiv.Perm (Fin 26) :=
  Equiv.ofBijective
    (fun x => (⟨witnessList26.getD x.val 0 % 26, Nat.mod_lt _ (by norm_num)⟩ : Fin 26))
    (by decide +kernel)

theorem witness26_cost : mismatchCount (adjG 26 9) (adjH 26 9) witness26 = 46 := by
  decide +kernel

theorem lower_26 (π : Equiv.Perm (Fin 26)) : 46 ≤ mismatchCount (adjG 26 9) (adjH 26 9) π := by
  obtain ⟨h1, h2⟩ := lower_of_parity _ _ (adjG_comm 26 9) (adjH_comm 26 9) (adjG_self 26 9) 42
    450 (lower_bound_of_roots (by norm_num) symmetries26 symmetries26_aut _ symmetries26_cover
      Certificates.N26.extensionsCostAtLeast_roots) total_26 π
  omega

theorem deltaEd_26 : (26 : ℝ) ^ 2 * deltaEd (graphG 26 9) (graphH 26 9) = 46 := by
  have h := deltaEd_value 25 9 46 adjG_26 adjH_26 lower_26 witness26 witness26_cost
  norm_num at h ⊢
  exact h

end B0102.CayleySumGraphs
