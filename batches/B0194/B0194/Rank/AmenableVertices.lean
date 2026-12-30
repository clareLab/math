module

public import B0194.Rank.AmenableReflection
public import B0194.Rank.AmenableRanks
public import B0194.Rank.SemidirectFolner
public import B0194.Rank.SemidirectProducts
public import B0194.Rank.TreeSelection
public import B0194.Rank.VertexRankGroup

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type u} [Group G]

theorem selectionInduction_of_amenable [UniqueProds G] (ha : IsAmenable G) :
    SelectionInduction G := by
  have : UniqueProds (SemidirectExtension.Extension G) := uniqueProds_extension
  have hk : IsAmenable (SemidirectExtension.Extension G) :=
    ha.semidirect (SemidirectExtension.shift G)
  intro H _ i hi ι _ W t
  apply PPSubspace.selection_induced_semidirect hi W t
  intro X hx
  let j : G →* SemidirectExtension.Extension G := SemidirectProduct.inr
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  exact (ppClosure_induced_amenable (i := j.comp i) (hj.comp hi)
    hk hk.integralRanks.denominator zero_lt_one X).mp hx

theorem integralRanks_of_amenable_vertices (T : TreeAction G)
    (h : ∀ v, IsAmenable (T.stab v) ∧ UniqueProds (T.stab v)) : IntegralRanks G := by
  have hd : ∀ v, RankDenominator (T.stab v) 1 := by
    intro v
    have := (h v).2
    exact (h v).1.integralRanks.denominator
  have hs : ∀ v, SelectionInduction (T.stab v) := by
    intro v
    have := (h v).2
    exact selectionInduction_of_amenable (h v).1
  intro m n A
  simpa using rankDenominator_of_selection T zero_lt_one hd hs m n A

theorem amenable_indicable_tree (T : TreeAction G)
    (h : ∀ v, IsAmenable (T.stab v) ∧ LocallyIndicable (T.stab v)) :
    IsTorsionFree G ∧ IntegralRanks G ∧ ∀ k : Subfield ℂ, CenterValuedAtiyah k G := by
  have hi := integralRanks_of_amenable_vertices T fun v => ⟨(h v).1, (h v).2.uniqueProds⟩
  exact ⟨isTorsionFree_of_indicableStabilizers T fun v => (h v).2, hi,
    hi.centerValuedAtiyah⟩

theorem selectionPreserved_of_edge {H : Subgroup G}
    (h : Finite H ∨ H.FiniteIndex ∨ (H.Normal ∧ IsCoamenable H)) :
    SelectionPreserved H := by
  rcases h with hf | hi | ⟨hn, hc⟩
  · exact selectionPreserved_of_finite
  · exact selectionPreserved_of_finiteIndex
  · exact selectionPreserved_of_normal hc

end B0194
