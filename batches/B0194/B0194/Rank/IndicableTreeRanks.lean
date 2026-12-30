module

public import B0194.Rank.IndicableReflection
public import B0194.Rank.IndicableTree

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace

universe u

variable {G : Type u} [Group G]

theorem LocallyIndicable.selectionInduction (hl : LocallyIndicable G) : SelectionInduction G := by
  intro H _ i hi ι _ W t
  let j : G →* SemidirectExtension.Extension G := SemidirectProduct.inr
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  exact selection_induced_semidirect hi W t (fun X =>
    (SemidirectExtension.locallyIndicable hl).reflects_ppClosure
      (j := j.comp i) (hj.comp hi) X)

theorem integralRanks_of_indicableStabilizers (T : TreeAction G)
    (hl : ∀ x, LocallyIndicable (T.stab x)) : IntegralRanks G := by
  have hd := rankDenominator_of_selection T zero_lt_one
    (fun x => (hl x).integralRanks.denominator) (fun x => (hl x).selectionInduction)
  exact fun m n A => by simpa using hd m n A

theorem indicable_tree_atiyah : Statements.IndicableTreeAtiyah.{u} := by
  intro G _ T hl
  have h := integralRanks_of_indicableStabilizers T hl
  exact ⟨isTorsionFree_of_indicableStabilizers T hl, h, h.centerValuedAtiyah ⊤⟩

end B0194
