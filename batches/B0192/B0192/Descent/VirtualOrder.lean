module

public import B0192.LocallyIndicable.BiOrder
public import B0192.Descent.FreeEdges

public section

namespace B0192

universe u

variable {G K : Type u} [Group G] [DivisionRing K]

theorem virtuallyLocallyIndicable_of_biOrder (N : Subgroup G) [N.FiniteIndex]
    [LinearOrder N] [MulLeftMono N] [MulRightMono N] : IsVirtuallyLocallyIndicable G :=
  ⟨N.normalCore, inferInstance, inferInstance,
    isLocallyIndicable_of_le N.normalCore_le (isLocallyIndicable_of_biOrder N)⟩

theorem CrossedProduct.hasUniqueLinnell_of_virtual_biOrder (X : CrossedProduct K G)
    (ht : IsTorsionFreeGroup G) (N : Subgroup G) [N.FiniteIndex]
    [LinearOrder N] [MulLeftMono N] [MulRightMono N] (T : TreeAction G)
    (hi : ∀ v : T.V, ∃ i : DivRep (X.sub (MulAction.stabilizer G v)), X.IsLinnell _ i) :
    X.HasUniqueLinnell := by
  obtain ⟨M, hn, hf, hl⟩ := virtuallyLocallyIndicable_of_biOrder N
  choose i he using hi
  exact (graphDescent G K T M X i ht hl he).1


end B0192
