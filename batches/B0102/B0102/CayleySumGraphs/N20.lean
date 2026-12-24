module

public import B0102.CayleySumGraphs.Value
public import B0102.Certificates.N20.Roots
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0102.CayleySumGraphs

open Finset B0035.Statements B0102.BranchAndBound

theorem adjG_20 : ∀ i j : ZMod 20, (graphG 20 7).Adj i j ↔ adjG 20 7 i.val j.val = true := by
  decide +kernel

theorem adjH_20 : ∀ u v : ZMod 20, (graphH 20 7).Adj u v ↔ adjH 20 7 u.val v.val = true := by
  decide +kernel

def symmetries20 : List (Equiv.Perm (Fin 20)) :=
  [Equiv.refl _, Equiv.addRight 10, Equiv.subLeft 3, (Equiv.addRight 10).trans (Equiv.subLeft 3)]

theorem symmetries20_aut :
    ∀ σ ∈ symmetries20, ∀ u v : Fin 20, adjH 20 7 (σ u) (σ v) = adjH 20 7 u v := by
  decide +kernel

theorem symmetries20_cover :
    ∀ y : Fin 20, ∃ σ ∈ symmetries20, ((σ y : Fin 20) : ℕ) ∈ [0, 1, 4, 5, 6] := by
  decide +kernel

theorem total_20 : (∑ x : Fin 20, ∑ y : Fin 20, if adjG 20 7 x y then 1 else 0) +
    (∑ u : Fin 20, ∑ v : Fin 20, if adjH 20 7 u v then 1 else 0) = 266 := by
  decide +kernel

def witnessList20 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 13]

noncomputable def witness20 : Equiv.Perm (Fin 20) :=
  Equiv.ofBijective
    (fun x => (⟨witnessList20.getD x.val 0 % 20, Nat.mod_lt _ (by norm_num)⟩ : Fin 20))
    (by decide +kernel)

theorem witness20_cost : mismatchCount (adjG 20 7) (adjH 20 7) witness20 = 34 := by
  decide +kernel

theorem lower_20 (π : Equiv.Perm (Fin 20)) : 34 ≤ mismatchCount (adjG 20 7) (adjH 20 7) π := by
  obtain ⟨h1, h2⟩ := lower_of_parity _ _ (adjG_comm 20 7) (adjH_comm 20 7) (adjG_self 20 7) 30
    266 (lower_bound_of_roots (by norm_num) symmetries20 symmetries20_aut _ symmetries20_cover
      Certificates.N20.extensionsCostAtLeast_roots) total_20 π
  omega

theorem deltaEd_20 : (20 : ℝ) ^ 2 * deltaEd (graphG 20 7) (graphH 20 7) = 34 := by
  have h := deltaEd_value 19 7 34 adjG_20 adjH_20 lower_20 witness20 witness20_cost
  norm_num at h ⊢
  exact h

end B0102.CayleySumGraphs
