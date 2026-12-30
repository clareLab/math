module

public import B0192.GraphRing.Characters

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem graphCombination_of_separable_kernels
    (hG : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ (χ : H →* Multiplicative ℤ) (M : Subgroup G), Function.Surjective χ ∧
        (∀ x : H, (x : G) ∈ M ↔ χ x = 1) ∧
        (∀ x : G, x ∉ M → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ x ∉ M ⊔ N))
    (hi : ∀ v, X.IsLinnell _ (i v)) (hR : IsSylvesterDomain (X.treeRing T i)) :
    (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsHughesFree ⊤ (X.treeRep T i U) := by
  obtain ⟨V, hV, -⟩ := sylvesterUniversal _ hR
  refine ⟨⟨V, hV⟩, fun U hU => ?_⟩
  have hl : IsLocallyIndicable G := by
    intro H hn hf
    obtain ⟨χ, _, hχ, -⟩ := hG H hn hf
    exact ⟨χ, hχ⟩
  let L : Subgroup G := ⊤
  apply X.isHughesFree_of_isLinnell
    (isLocallyIndicable_of_injective L.subtype L.subtype_injective hl)
  apply X.isLinnell_of_powerIndependentCharacters
    (X.isEpic_treeRep T i (fun v => (hi v).2.1) hU.2.1)
  intro H hf hn
  let e := H.equivMapOfInjective L.subtype L.subtype_injective
  have hn' : H.map L.subtype ≠ ⊥ := fun h =>
    hn ((Subgroup.map_eq_bot_iff_of_injective H L.subtype_injective).1 h)
  have hf' : (H.map L.subtype).FG :=
    IsMulFG.of_surjective (L.subtype.subgroupMap H) (L.subtype.subgroupMap_surjective H)
  obtain ⟨χ, M, hχ, hm, hs⟩ := hG _ hn' hf'
  refine ⟨χ.comp e.toMonoidHom, hχ.comp e.surjective, ?_⟩
  exact X.isPowerIndependentAlong_of_independentCosets
    (X.independentCosets_of_separable hi hR hU hs) fun x => hm (e x)

end B0192.CrossedProduct
