module

public import B0194.Rank.IndicableRank
public import B0194.Rank.VirtuallyIndicableVertices

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace

universe u

variable {G : Type u} [Group G]

theorem SelectionPreserved.trans {H L : Subgroup G} (hl : SelectionPreserved L)
    (h : H ≤ L) (hh : SelectionPreserved (H.subgroupOf L)) : SelectionPreserved H := by
  intro K _ i hi he ι _ X t
  let j := i.codRestrict L (fun x => h (he ▸ (show i x ∈ i.range from ⟨x, rfl⟩)))
  have hj : Function.Injective j := fun _ _ e => hi (congrArg Subtype.val e)
  have hr : j.range = H.subgroupOf L := by
    ext x
    change (∃ y, j y = x) ↔ x.val ∈ H
    rw [← he]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  have ha (W : InvariantSubspace ι K) :
      induced hi W = induced L.subtype_injective (induced hj W) :=
    (induced_induced hj L.subtype_injective W).symm
  rw [ha, hl _ L.subtype L.subtype_injective L.range_subtype, hh _ j hj hr, ← ha]

theorem HasCoamenableSeries.selectionPreserved {H : Subgroup G} (hs : HasCoamenableSeries H) :
    SelectionPreserved H := by
  induction hs with
  | finite => exact selectionPreserved_of_finite
  | top => exact selectionPreserved_of_finiteIndex
  | step H L h hl _ ih => exact (selectionPreserved_of_edge (Or.inr hl)).trans h ih

theorem indicable_tree_series : Statements.IndicableTreeSeries.{u} := by
  intro G _ T hl hs
  have he : ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x)) := by
    intro x y he
    rcases hs x y he with ha | hh
    · have := (hl x).uniqueProds
      intro K _ i hi _ ι _ W t
      exact selectionInduction_of_amenable ha K i hi ι W t
    exact hh.selectionPreserved
  have hd := (TreeAction.rankDenominator_iff_of_edgeSelection he zero_lt_one).mpr
    (fun x => (hl x).integralRanks.denominator)
  have hi : IntegralRanks G := fun m n A => by simpa using hd m n A
  exact ⟨isTorsionFree_of_indicableStabilizers T hl, hi, hi.centerValuedAtiyah⟩

theorem virtually_indicable_ranks : Statements.VirtuallyIndicableRanks.{u} := by
  intro G _ H hl
  constructor
  · intro hf
    have h := RankDenominator.of_finiteIndex H hl.integralRanks.denominator
    rw [one_mul] at h
    exact h
  intro hh d π
  have ht := twists_of_isCoamenable π H hh (hl.twists _)
  exact ⟨ht, bettiTwists_of_twists π ht⟩

theorem VirtuallyLocallyIndicable.twists (h : VirtuallyLocallyIndicable G)
    {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) : Twists π := by
  obtain ⟨H, _, hl⟩ := h
  exact twists_of_isCoamenable π H (isCoamenable_of_finiteIndex H) (hl.twists _)

end B0194
