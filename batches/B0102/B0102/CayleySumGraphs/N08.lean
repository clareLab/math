module

public import B0102.CayleySumGraphs.Value
public import B0102.Certificates.N08.Roots
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0102.CayleySumGraphs

open Finset B0035.Statements B0102.BranchAndBound

theorem adjG_8 : ∀ i j : ZMod 8, (graphG 8 3).Adj i j ↔ adjG 8 3 i.val j.val = true := by
  decide +kernel

theorem adjH_8 : ∀ u v : ZMod 8, (graphH 8 3).Adj u v ↔ adjH 8 3 u.val v.val = true := by
  decide +kernel

def symmetries8 : List (Equiv.Perm (Fin 8)) :=
  [Equiv.refl _, Equiv.addRight 4, Equiv.subLeft 1, (Equiv.addRight 4).trans (Equiv.subLeft 1)]

theorem symmetries8_aut :
    ∀ σ ∈ symmetries8, ∀ u v : Fin 8, adjH 8 3 (σ u) (σ v) = adjH 8 3 u v := by
  decide +kernel

theorem symmetries8_cover :
    ∀ y : Fin 8, ∃ σ ∈ symmetries8, ((σ y : Fin 8) : ℕ) ∈ [0, 2] := by
  decide +kernel

theorem total_8 : (∑ x : Fin 8, ∑ y : Fin 8, if adjG 8 3 x y then 1 else 0) +
    (∑ u : Fin 8, ∑ v : Fin 8, if adjH 8 3 u v then 1 else 0) = 42 := by
  decide +kernel

def witnessList8 : List ℕ :=
  [0, 1, 3, 2, 4, 6, 7, 5]

noncomputable def witness8 : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective
    (fun x => (⟨witnessList8.getD x.val 0 % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8))
    (by decide +kernel)

theorem witness8_cost : mismatchCount (adjG 8 3) (adjH 8 3) witness8 = 10 := by
  decide +kernel

theorem lower_8 (π : Equiv.Perm (Fin 8)) : 10 ≤ mismatchCount (adjG 8 3) (adjH 8 3) π := by
  obtain ⟨h1, h2⟩ := lower_of_parity _ _ (adjG_comm 8 3) (adjH_comm 8 3) (adjG_self 8 3) 6
    42 (lower_bound_of_roots (by norm_num) symmetries8 symmetries8_aut _ symmetries8_cover
      Certificates.N08.extensionsCostAtLeast_roots) total_8 π
  omega

theorem deltaEd_8 : (8 : ℝ) ^ 2 * deltaEd (graphG 8 3) (graphH 8 3) = 10 := by
  have h := deltaEd_value 7 3 10 adjG_8 adjH_8 lower_8 witness8 witness8_cost
  norm_num at h ⊢
  exact h

end B0102.CayleySumGraphs
