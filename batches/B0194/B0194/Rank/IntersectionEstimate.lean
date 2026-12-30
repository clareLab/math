module

public import B0194.Rank.PPClosure

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

variable {ι κ G : Type*} [Group G] [Fintype ι] [Fintype κ]

theorem dimension_sub_inf_le (T : L2 (ι × G) →L[ℂ] L2 (κ × G))
    (ht : CommutesWithRightTranslations T)
    {W : InvariantSubspace ι G} {Y : InvariantSubspace κ G}
    (h : ∀ x ∈ W.1, T x ∈ Y.1) (X : InvariantSubspace ι G) (Z : InvariantSubspace κ G) :
    dim X - dim (X ⊓ comapInv T ht Z) ≤ dimDist dim X W + dimDist dim Z Y := by
  let V := comapInv T ht Y
  let U := comapInv T ht Z
  have hw : W ≤ V := fun x hx => h x hx
  have hx := isDimension.mono (inf_le_inf_left X hw)
  have he := (isDimension.sub_le_dimDist (X ⊓ V) (X ⊓ U)).trans
    ((isDimension.dimDist_inf_le X V U).trans (dimDist_comapInv_le T ht Y Z))
  rw [dimDist_comm dim Y Z] at he
  have h1 := isDimension.mono (inf_le_right : X ⊓ W ≤ W)
  change dim X - dim (X ⊓ U) ≤ _ + _
  rw [dimDist]
  linarith

end B0194
