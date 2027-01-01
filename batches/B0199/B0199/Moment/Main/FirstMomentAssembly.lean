module

public import B0199.Moment.Main.SmallRankDetection
public import B0199.Moment.Main.LiftableColumns
public import B0199.Moment.Main.SelmerReductions
public import B0199.Moment.Main.MatchingBound
public import B0199.Moment.Main.CupProducts.UnramifiedCup
public import B0199.Moment.Main.RequiredMass

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

theorem generatingColumns_of_rankBound (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (hrank : RankBoundP) : GeneratingColumnsP := by
  intro D
  filter_upwards [liftableColumns hfib hbig D] with H hH χ hlow hgen
  obtain ⟨d, hd⟩ := hH χ hlow hgen
  exact ⟨d, hd, hrank D d χ⟩

theorem firstMomentBounds_of_firstMoment (hfib : Arith.CharacterFibres)
    (hdet : Arith.FrobeniusDetectionP) (hsm : Arith.SupportMomentsP)
    (hbig : Arith.EnlargedSetSpec) (hcount : Arith.CocycleCountP)
    (hcup : Local.CupReciprocityOdd) (htce : Local.TameCupErrorOdd)
    (hsec : Local.SectionFamiliesP) (hunr : Means.UnramifiedCupCoboundary)
    (hfm : FirstMomentP) (hreq : RequiredMassP) :
    FirstMomentBoundsP :=
  firstMomentBounds_of_parts hfib hbig hsm hcount hfm
    (generatingColumns_of_rankBound hfib hbig (rankBound hcount hfib))
    (detectionMass hfib hbig hdet) (smallRankDetection hfib hbig hsec hcup htce hunr) hreq

theorem firstMomentBounds_of_offMatchingSum (hwsc : Arith.WeightedSupportCounts)
    (hfib : Arith.CharacterFibres) (hdet : Arith.FrobeniusDetectionP) (hsm : Arith.SupportMomentsP)
    (hbig : Arith.EnlargedSetSpec) (hcount : Arith.CocycleCountP)
    (hcup : Local.CupReciprocityOdd) (htce : Local.TameCupErrorOdd)
    (hsec : Local.SectionFamiliesP) (htg : Local.TameGeneratorP)
    (hmo : Algebra.MatchingOdd)
    (hoff : OffMatchingSumP) (hreq : RequiredMassP) :
    FirstMomentBoundsP :=
  firstMomentBounds_of_firstMoment hfib hdet hsm hbig hcount hcup htce hsec
    CupProducts.unramifiedCupCoboundary
    (firstMoment_of_split hwsc hfib hbig hsec htg hcount (matchingBound hmo hbig hsec hsm) hoff)
    hreq

theorem firstMomentBounds_of_offMatchingOn (hwsc : Arith.WeightedSupportCounts)
    (hfib : Arith.CharacterFibres) (hdet : Arith.FrobeniusDetectionP) (hsm : Arith.SupportMomentsP)
    (hbig : Arith.EnlargedSetSpec) (hcount : Arith.CocycleCountP)
    (hcup : Local.CupReciprocityOdd) (htce : Local.TameCupErrorOdd)
    (hsec : Local.SectionFamiliesP) (htg : Local.TameGeneratorP) (hmo : Algebra.MatchingOdd)
    (hon : OffMatchingOnP) : FirstMomentBoundsP :=
  firstMomentBounds_of_offMatchingSum hwsc hfib hdet hsm hbig hcount hcup htce hsec htg hmo
    (offMatchingSum_of_on hon) (requiredMass_of_on hwsc hfib hbig hsec htg hcount hsm hmo hon)

theorem firstMomentConditional_of_offMatchingOn (hon : OffMatchingOnP) : FirstMomentConditional :=
  fun hwsc hfib _ hdet hsm _ hbig _ hcount _ htg hcup htce hsec _ _ _ hmo _ =>
    firstMomentBounds_of_offMatchingOn hwsc hfib hdet hsm hbig hcount hcup htce hsec htg hmo hon

end B0199.Moment.Main
