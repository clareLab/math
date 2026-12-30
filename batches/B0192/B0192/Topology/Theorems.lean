module

public import B0192.Topology.CoverCharacters
public import B0192.Tree.VirtualIndicability
public import B0192.GraphRing.Combination

public section

namespace B0192

open FundamentalInclusion MulAction

universe u v

theorem compactGeneration : CompactGeneration.{u} := by
  intro X _ _ _ x hm
  constructor
  · intro hf
    exact exists_compact_surjective x
  rintro ⟨A, ha, hc, _, hs⟩
  exact hm.fg_of_compact_surjective ha hc hs

theorem compactAbelianRepresentations : CompactAbelianRepresentations.{u, v} := by
  intro X _ _ x hm A ha hc hp f hs
  obtain ⟨B, hb, h, hh⟩ := compact_character_extension.{u, v} hm ha hc hp hs
  exact ⟨B, h, hb, hh⟩


variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (hm : IsThreeManifold X) (x : X)

include hm in
theorem locallyIndicable_iff_noncompactCoverCharacters
    (χ : FundamentalGroup X x →* Multiplicative ℤ) (hs : Function.Surjective χ) :
    IsLocallyIndicable (FundamentalGroup X x) ↔ NoncompactCoverCharacters X := by
  let _ := hm.locallyPathConnected
  let _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  refine ⟨noncompactCoverCharacters_of_locallyIndicable hm x, fun hc => ?_⟩
  let e : (⊤ : Subgroup (FundamentalGroup X x)) ≃* FundamentalGroup X x := Subgroup.topEquiv
  have he := hc.locallyIndicable hm x ⊤ (χ.comp e.toMonoidHom) (hs.comp e.surjective)
  exact isLocallyIndicable_of_injective e.symm.toMonoidHom e.symm.injective he

include hm in
theorem NoncompactCoverCharacters.hasUniqueLinnell [Group.ResiduallyFinite (FundamentalGroup X x)]
    (hc : NoncompactCoverCharacters X) (ht : IsTorsionFreeGroup (FundamentalGroup X x))
    (T : TreeAction (FundamentalGroup X x)) (F : Finset T.V)
    (hF : ∀ v, ∃ g : FundamentalGroup X x, ∃ f ∈ F, v = g • f)
    (he : ∀ y ∈ F, ∃ z, T.graph.Adj y z ∧ ∀ a b : FundamentalGroup X x,
      a • y = y → a • z = z → b • y = y → b • z = z → a * b = b * a)
    (hv : ∀ y ∈ F, ∃ a b : FundamentalGroup X x,
      a • y = y ∧ b • y = y ∧ a * b ≠ b * a)
    {K : Type u} [DivisionRing K] (S : CrossedProduct K (FundamentalGroup X x))
    (hi : ∀ v : T.V, ∃ i : DivRep (S.sub (stabilizer (FundamentalGroup X x) v)),
      S.IsLinnell _ i) : S.HasUniqueLinnell := by
  obtain ⟨N, hn, hf, χ, hs⟩ := T.exists_finiteIndex_character F hF he hv
  choose i h using hi
  exact (graphDescent _ K T N S i ht (hc.locallyIndicable hm x N χ hs) h).1


end B0192
