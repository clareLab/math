module

public import B0102.CayleySumGraphs.Value
public import B0102.Certificates.N14.Roots
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0102.CayleySumGraphs

open Finset B0035.Statements B0102.BranchAndBound

theorem adjG_14 : ∀ i j : ZMod 14, (graphG 14 5).Adj i j ↔ adjG 14 5 i.val j.val = true := by
  decide +kernel

theorem adjH_14 : ∀ u v : ZMod 14, (graphH 14 5).Adj u v ↔ adjH 14 5 u.val v.val = true := by
  decide +kernel

def symmetries14 : List (Equiv.Perm (Fin 14)) :=
  [Equiv.refl _, Equiv.addRight 7, Equiv.subLeft 2, (Equiv.addRight 7).trans (Equiv.subLeft 2)]

theorem symmetries14_aut :
    ∀ σ ∈ symmetries14, ∀ u v : Fin 14, adjH 14 5 (σ u) (σ v) = adjH 14 5 u v := by
  decide +kernel

theorem symmetries14_cover :
    ∀ y : Fin 14, ∃ σ ∈ symmetries14, ((σ y : Fin 14) : ℕ) ∈ [0, 1, 3, 4] := by
  decide +kernel

theorem total_14 : (∑ x : Fin 14, ∑ y : Fin 14, if adjG 14 5 x y then 1 else 0) +
    (∑ u : Fin 14, ∑ v : Fin 14, if adjH 14 5 u v then 1 else 0) = 130 := by
  decide +kernel

def witnessList14 : List ℕ :=
  [0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 11, 12, 13, 9]

noncomputable def witness14 : Equiv.Perm (Fin 14) :=
  Equiv.ofBijective
    (fun x => (⟨witnessList14.getD x.val 0 % 14, Nat.mod_lt _ (by norm_num)⟩ : Fin 14))
    (by decide +kernel)

theorem witness14_cost : mismatchCount (adjG 14 5) (adjH 14 5) witness14 = 22 := by
  decide +kernel

theorem lower_14 (π : Equiv.Perm (Fin 14)) : 22 ≤ mismatchCount (adjG 14 5) (adjH 14 5) π := by
  obtain ⟨h1, h2⟩ := lower_of_parity _ _ (adjG_comm 14 5) (adjH_comm 14 5) (adjG_self 14 5) 18
    130 (lower_bound_of_roots (by norm_num) symmetries14 symmetries14_aut _ symmetries14_cover
      Certificates.N14.extensionsCostAtLeast_roots) total_14 π
  omega

theorem deltaEd_14 : (14 : ℝ) ^ 2 * deltaEd (graphG 14 5) (graphH 14 5) = 22 := by
  have h := deltaEd_value 13 5 22 adjG_14 adjH_14 lower_14 witness14 witness14_cost
  norm_num at h ⊢
  exact h

end B0102.CayleySumGraphs
