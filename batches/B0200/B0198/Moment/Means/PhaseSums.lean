module

public import B0198.Moment.Means.WeightedCounts
public import B0198.Moment.Means.FrameCount
public import B0198.Moment.Means.LiftBounds
public import B0198.Moment.Means.TableCount
public import B0198.Moment.Means.LabelCount

@[expose] public section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment Filter Topology

theorem specificationCount (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies)
    (htame : B0198.Moment.Local.TameGeneratorVanishing) (hsup : B0198.Moment.Arith.SupportMoments)
    {D : Datum} (d : LowDatum D) (R k : ℕ) (hk : 7 ≤ k) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X,
      ((tableSet_finite d k X hfin R x).toFinset.card : ℝ) *
        (columnSet_finite d k X hfin x).toFinset.card *
          (labelSet_finite d k X hfin x).toFinset.card ≤ Real.exp (C * (1 + bOf X) ^ 3) :=
  specificationCount_of hfin d R k (card_tableSet_bound hfin hbig hsec htame hsup d R k hk)
    (labelBound_of hbig hsec htame hsup d k 2 (by norm_num) hk)
    (labelBound_of hbig hsec htame hsup d k 3 (by norm_num) hk)

theorem liftPowerBound (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : B0198.Moment.Local.SectionFamilies) (htame : B0198.Moment.Local.TameGeneratorVanishing)
    (hsup : B0198.Moment.Arith.SupportMoments) (hfacts : B0198.Moment.Cube.StrictLabelFactsSplit)
    {D : Datum} (d : LowDatum D) (R k : ℕ) (hk : 7 ≤ k) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X,
      (1 + ((liftSetOf d k X R x).card : ℝ)) ^ (liftExponent d k X R x + 1) ≤
        Real.exp (C * (1 + bOf X) ^ 3) :=
  liftPowerBound_of hbig hsec hsup hfacts.2.2.2.1 d R k hk
    (labelBound_of hbig hsec htame hsup d k (k + 1) (by omega) hk)

theorem phaseSumsPaired (h1 : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (h2 : B0198.Moment.Arith.GaloisRectangleDyadic) (h3 : B0198.Moment.Arith.GridDecompositionAll)
    (h4 : B0198.Moment.Arith.SupportMoments) (h5 : B0198.Moment.Arith.IsEnlargedAll)
    (h6 : B0198.Moment.Local.TameGeneratorVanishing)
    (h7 : B0198.Moment.Arith.PrefixFieldBounds) (h8 : B0198.Moment.Cube.StrictLabelFactsSplit)
    (h9 : B0198.Moment.Cube.MissingCornerClosure)
    (h10 : B0198.Moment.Cube.PrefixCocycleOfLiftsFixed)
    (h11 : B0198.Moment.Cube.CubePhase) (h12 : B0198.Moment.Main.FirstMomentBoundsPaired)
    (h14 : B0198.Moment.Arith.InteriorEndpointMass) (h15 : B0198.Moment.Local.SectionFamilies)
    (h16 : B0198.Moment.Arith.SampleDensity) (h18 : B0198.Moment.Arith.LocalClassFromCharacters) :
    PhaseSumsPaired :=
  phaseSumsPaired_of_weightBound h1 h3 h4 h5 h15 h8 h12 h14 h18 h16 h2 h6 h10 h7 h11 h9
    fun _ d R k _ hk => specificationWeight_of h1 d R k
      (specificationCount h1 h5 h15 h6 h4 d R k hk)
      (liftPowerBound h5 h15 h6 h4 h8 d R k hk) (frameBoxCount h1 h3 h4 h5 h15 d k hk)

end B0198.Moment.Means
