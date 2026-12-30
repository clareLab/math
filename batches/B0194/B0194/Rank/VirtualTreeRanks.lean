module

public import B0194.Rank.LocalReflection
public import B0194.Rank.IteratedTreeCenter

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type u} [Group G] {T : TreeAction G}

theorem TreeAction.selectionPreserved_of_local
    (h : ∀ v, (∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
        (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨
      ∀ w, T.graph.Adj v w → HasCoamenableSeries ((T.stab w).subgroupOf (T.stab v))) :
    ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x)) := by
  intro x y he
  rcases h x with hl | hs
  · intro K _ i hi _ ι _ W t
    exact selectionInduction_of_local hl K i hi ι W t
  exact (hs y he).selectionPreserved

theorem TreeAction.selectionPreserved_of_virtual
    (h : ∀ v, VirtuallyLocallyIndicable (T.stab v)) :
    ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x)) := by
  intro x y _ K _ i hi _ ι _ W t
  exact (h x).selectionInduction K i hi ι W t

theorem TreeAction.integralRanks_of_local
    (h : ∀ v, (∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
        (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨
      ∀ w, T.graph.Adj v w → HasCoamenableSeries ((T.stab w).subgroupOf (T.stab v)))
    (hi : ∀ v, IntegralRanks (T.stab v)) : IntegralRanks G := by
  have hd := (rankDenominator_iff_of_edgeSelection (selectionPreserved_of_local h)
    zero_lt_one).mpr (fun v => (hi v).denominator)
  exact fun m n A => by simpa using hd m n A

theorem TreeAction.centerValuedAtiyah_of_local
    (h : ∀ v, (∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
        (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨
      ∀ w, T.graph.Adj v w → HasCoamenableSeries ((T.stab w).subgroupOf (T.stab v)))
    (hd : ∀ v, ∃ d, IsLcmFiniteSubgroupOrders (T.stab v) d)
    (hc : ∀ v, CenterValuedAtiyah ⊤ (T.stab v)) : CenterValuedAtiyah ⊤ G := by
  refine centerValuedAtiyah_of_edgeSelection (selectionPreserved_of_local h) ?_ hc
  intro v
  obtain ⟨d, hl⟩ := hd v
  exact ⟨d, hl.1, (hc v).denominator hl⟩

end B0194
