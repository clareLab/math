module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace B0163

variable {Γ : Type*} [Group Γ]

theorem finite_setOf_index_eq [Group.FG Γ] (i : ℕ) (hi : i ≠ 0) :
    {H : Subgroup Γ | H.index = i}.Finite := by
  classical
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.1 ‹Group.FG Γ›
  have : Finite S := hSfin.to_subtype
  have hfin : ∀ H : {H : Subgroup Γ | H.index = i}, Finite (Γ ⧸ (H : Subgroup Γ)) := fun H => by
    have : (H : Subgroup Γ).FiniteIndex := ⟨by rw [H.2]; exact hi⟩
    exact Subgroup.finite_quotient_of_finiteIndex
  let e : ∀ H : {H : Subgroup Γ | H.index = i}, Γ ⧸ (H : Subgroup Γ) ≃ Fin i := fun H =>
    haveI := hfin H
    (Finite.equivFin _).trans (finCongr H.2)
  let ψ : ∀ H : {H : Subgroup Γ | H.index = i}, Γ →* Equiv.Perm (Fin i) := fun H =>
    (Equiv.permCongrHom (e H)).toMonoidHom.comp (MulAction.toPermHom Γ (Γ ⧸ (H : Subgroup Γ)))
  let code : {H : Subgroup Γ | H.index = i} → (S → Equiv.Perm (Fin i)) × Fin i :=
    fun H => (fun s => ψ H (s : Γ), e H ((1 : Γ) : Γ ⧸ (H : Subgroup Γ)))
  have hmem : ∀ H : {H : Subgroup Γ | H.index = i}, ∀ g : Γ,
      g ∈ (H : Subgroup Γ) ↔ ψ H g (e H ((1 : Γ) : Γ ⧸ (H : Subgroup Γ))) =
        e H ((1 : Γ) : Γ ⧸ (H : Subgroup Γ)) := by
    intro H g
    have h1 : ψ H g (e H ((1 : Γ) : Γ ⧸ (H : Subgroup Γ))) =
        e H ((g : Γ) : Γ ⧸ (H : Subgroup Γ)) := by
      simp [ψ, Equiv.permCongrHom, Equiv.permCongr_apply]
    rw [h1, (e H).injective.eq_iff, QuotientGroup.eq, mul_one, inv_mem_iff]
  have hinj : Function.Injective code := by
    intro H₁ H₂ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hψ : ψ H₁ = ψ H₂ := MonoidHom.eq_of_eqOn_dense hS fun s hs =>
      congrFun h1 ⟨s, hs⟩
    have h2' : e H₁ ((1 : Γ) : Γ ⧸ (H₁ : Subgroup Γ)) =
        e H₂ ((1 : Γ) : Γ ⧸ (H₂ : Subgroup Γ)) := h2
    apply Subtype.ext
    ext g
    rw [hmem H₁ g, hmem H₂ g, hψ, h2']
  exact Set.finite_coe_iff.1 (Finite.of_injective code hinj)

theorem finite_setOf_index_le [Group.FG Γ] (j : ℕ) :
    {H : Subgroup Γ | H.index ≠ 0 ∧ H.index ≤ j}.Finite := by
  have hsub : {H : Subgroup Γ | H.index ≠ 0 ∧ H.index ≤ j} ⊆
      ⋃ i ∈ Finset.Icc 1 j, {H : Subgroup Γ | H.index = i} := by
    intro H hH
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc]
    exact ⟨H.index, ⟨Nat.one_le_iff_ne_zero.2 hH.1, hH.2⟩, rfl⟩
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun i hi => ?_) hsub
  exact finite_setOf_index_eq i (by have := (Finset.mem_Icc.1 hi).1; omega)

end B0163
