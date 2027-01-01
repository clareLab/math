module

public import B0198.Moment.Means.Positions
public import B0198.Moment.Cube.ActivePositionExistence
public import B0198.Moment.Local.Conditions

@[expose] public section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment

theorem activePositionExistence_of (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies) :
    Positions.ActivePositionExistence := by
  intro D d k hk
  refine ⟨16, fun X hX a hreq θ hθ hcol hfull hend => ?_⟩
  exact B0198.Moment.Cube.activePositionExistence (hbig D) d (Classical.epsilon_spec (hsec D d))
    hk hX hreq hθ hcol hfull hend

theorem activePositionUniqueness_from (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies) :
    B0198.Moment.Cube.ActivePositionUniqueness :=
  B0198.Moment.Cube.activePositionUniqueness_of hbig fun D d => Classical.epsilon_spec (hsec D d)

end B0198.Moment.Means
