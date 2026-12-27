module

public import B0169.HomogeneousRegularSequence
public import B0169.QuadricsDimension

@[expose] public section

namespace B0169

theorem quadricsRegularOfPolarSlope_of_quadricsDimensionOfPolarSlope
    (h : QuadricsDimensionOfPolarSlope) : QuadricsRegularOfPolarSlope := by
  intro K _ _ σ _ m A hA
  exact isWeaklyRegular_of_ringKrullDim_quotient_add_le _
    (fun l => ⟨2, two_pos, isHomogeneous_quadraticPolynomial (A l)⟩) (h K σ m A hA)

end B0169
