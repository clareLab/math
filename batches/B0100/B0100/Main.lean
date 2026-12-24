module

public import B0100.Pullback
public import B0100.Induction
public import B0100.Wreath
public import B0100.SL2.Subgroups
public import B0100.SL2.Integral
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Basic.Finite.Prod

@[expose] public section

namespace B0100

open Statements

theorem five_le_card_alternatingGroup : 5 ≤ Nat.card (alternatingGroup (Fin 5)) := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

theorem non_conjugate_lift (G : Type) [Group G] [Finite G] (H₁ H₂ : Subgroup G)
    (hcard : Nat.card H₁ = Nat.card H₂)
    (hconj : ∀ g : G, H₁.map (MulAut.conj g).toMonoidHom ≠ H₂) :
    ∃ (G' : Type) (_ : Group G') (_ : Finite G') (π : G' →* G) (N : ℕ)
      (ι : G' →* Equiv.Perm (Fin N)),
      Function.Surjective π ∧ Function.Injective ι ∧
      IsEmpty ((H₁.comap π).map ι ≃* (H₂.comap π).map ι) ∧
      ((H₁.comap π).map ι).normalCore = ⊥ ∧ ((H₂.comap π).map ι).normalCore = ⊥ ∧
      (IntegrallyEquivalent H₁ H₂ →
        IntegrallyEquivalent ((H₁.comap π).map ι) ((H₂.comap π).map ι)) ∧
      (SolvablyEquivalent H₁ H₂ →
        SolvablyEquivalent ((H₁.comap π).map ι) ((H₂.comap π).map ι)) := by
  classical
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hZ : Subgroup.center (alternatingGroup (Fin 5)) = ⊥ :=
    alternatingGroup.center_eq_bot (by simp)
  have hfin : Finite (WreathProduct (alternatingGroup (Fin 5)) G ((G ⧸ H₁) ⊕ G)) :=
    Finite.of_injective (fun x => (x.left, x.right)) fun x y h =>
      SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hcard5 : 5 ≤ Nat.card (WreathProduct (alternatingGroup (Fin 5)) G ((G ⧸ H₁) ⊕ G)) := by
    refine five_le_card_alternatingGroup.trans (Nat.card_le_card_of_injective
      (fun b : alternatingGroup (Fin 5) =>
        (SemidirectProduct.inl (Pi.mulSingle (Sum.inr 1 : (G ⧸ H₁) ⊕ G) b) :
          WreathProduct (alternatingGroup (Fin 5)) G ((G ⧸ H₁) ⊕ G))) ?_)
    intro b b' h
    have h' := congrFun (SemidirectProduct.inl_injective h) (Sum.inr 1)
    simpa using h'
  refine ⟨WreathProduct (alternatingGroup (Fin 5)) G ((G ⧸ H₁) ⊕ G), inferInstance, hfin,
    SemidirectProduct.rightHom, _, regularEmbedding _, SemidirectProduct.rightHom_surjective,
    regularEmbedding_injective _, isEmpty_mulEquiv_map hZ H₁ H₂ hcard hconj _
      (regularEmbedding_injective _), normalCore_map_regularEmbedding _ hcard5 _,
    normalCore_map_regularEmbedding _ hcard5 _, fun h => ?_, fun h => ?_⟩
  · have := Fintype.ofFinite (WreathProduct (alternatingGroup (Fin 5)) G ((G ⧸ H₁) ⊕ G))
    exact IntegrallyEquivalent.map (regularEmbedding_injective _)
      (IntegrallyEquivalent.comap h _ SemidirectProduct.rightHom_surjective)
  · exact SolvablyEquivalent.map (regularEmbedding_injective _)
      (SolvablyEquivalent.comap h _ SemidirectProduct.rightHom_surjective)

theorem sl2_equivalent_pair :
    Nat.card binaryIcosahedral₁ = 120 ∧ Nat.card binaryIcosahedral₂ = 120 ∧
      (∀ g, binaryIcosahedral₁.map (MulAut.conj g).toMonoidHom ≠ binaryIcosahedral₂) ∧
      IntegrallyEquivalent binaryIcosahedral₁ binaryIcosahedral₂ ∧
      SolvablyEquivalent binaryIcosahedral₁ binaryIcosahedral₂ :=
  ⟨card_binaryIcosahedral₁, card_binaryIcosahedral₂, not_conjugate,
    integrallyEquivalent_binaryIcosahedral, solvablyEquivalent_binaryIcosahedral⟩

theorem core_free_equivalent_non_isomorphic : CoreFreeEquivalentNonIsomorphic := by
  obtain ⟨G', _, _, π, N, ι, -, -, hiso, hc₁, hc₂, hint, hsolv⟩ :=
    non_conjugate_lift (Matrix.SpecialLinearGroup (Fin 2) (ZMod 29)) binaryIcosahedral₁
      binaryIcosahedral₂ (by rw [card_binaryIcosahedral₁, card_binaryIcosahedral₂]) not_conjugate
  exact ⟨N, _, _, hiso, hc₁, hc₂, hint integrallyEquivalent_binaryIcosahedral,
    hsolv solvablyEquivalent_binaryIcosahedral⟩

theorem solvably_equivalent_not_isomorphic :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H₁ H₂ : Subgroup G),
      SolvablyEquivalent H₁ H₂ ∧ IsEmpty (H₁ ≃* H₂) := by
  obtain ⟨N, H₁, H₂, hiso, -, -, -, hs⟩ := core_free_equivalent_non_isomorphic
  exact ⟨Equiv.Perm (Fin N), inferInstance, inferInstance, H₁, H₂, hs, hiso⟩

end B0100
