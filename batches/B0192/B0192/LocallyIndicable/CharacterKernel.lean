module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

public section

namespace B0192

variable {G : Type*} [Group G]

theorem exists_finite_character_test [IsMulFG G] (N : Subgroup G) :
    ∃ S : Finset G, (S : Set G) ⊆ N ∧
      ∀ χ : G →* Multiplicative ℤ, (∀ s ∈ S, χ s = 1) → N ≤ χ.ker := by
  classical
  let p : G →* Group.Abelianization G := Group.Abelianization.of
  let _ : IsMulFG (Group.Abelianization G) :=
    IsMulFG.of_surjective p (Group.Abelianization.surjective_of G)
  let _ : Module.Finite ℤ (Additive (Group.Abelianization G)) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)
  let K := N.map p
  have hf : K.FG := by
    rw [Subgroup.fg_iff_add_fg]
    exact (Submodule.fg_iff_addSubgroup_fg K.toAddSubgroup.toIntSubmodule).mp
      (isNoetherian_def.mp
        (inferInstance : IsNoetherian ℤ (Additive (Group.Abelianization G))) _)
  obtain ⟨T, ht, he⟩ := (Subgroup.fg_iff _).mp hf
  have h (x : T) : ∃ y ∈ N, p y = x.val := by
    change x.val ∈ K
    rw [← ht]
    exact Subgroup.subset_closure x.2
  choose v hv hv' using h
  let _ := he.fintype
  let S := Finset.univ.image v
  refine ⟨S, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact hv z
  intro χ hχ
  let ψ := Group.Abelianization.lift χ
  have hk : K ≤ ψ.ker := by
    rw [← ht, Subgroup.closure_le]
    intro x hx
    let a : T := ⟨x, hx⟩
    change ψ a.val = 1
    rw [← hv' a]
    exact hχ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  intro x hx
  exact hk (show p x ∈ K from ⟨x, hx, rfl⟩)

end B0192
