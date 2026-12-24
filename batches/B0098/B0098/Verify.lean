module

public import B0098.Classification.PureStates
public import B0098.Classification.Typicality

public section

namespace B0098

theorem R0227 : Statements.SmoothingLaminarFamilies := fun Λ _ _ F =>
  ⟨(laminar_iff_smoothing Λ F).symm, laminar_smoothing_bound Λ F⟩

theorem R0228 : Statements.SmoothingPureStates := fun Λ _ _ F =>
  ⟨(crossFree_iff_pure_smoothing Λ F).symm, pure_smoothing_bound Λ F⟩

theorem R0229 : Statements.LaminarTypicality :=
  laminar_typicality

#print axioms R0227
#print axioms R0228
#print axioms R0229

end B0098
