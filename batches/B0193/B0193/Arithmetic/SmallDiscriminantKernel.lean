module

public import B0193.Arithmetic.UnramifiedDegree
public import B0193.Arithmetic.OrdinaryIntersection
public import B0193.Arithmetic.FiniteUnramified
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

public section

open NumberField

namespace B0193

theorem small_discriminant_kernel : Statements.SmallDiscriminantKernel := by
  intro p hp K Ω _ _ _ _ _ hk hd
  rw [ordinary_intersection p K Ω]
  apply top_unique
  apply le_iInf
  rintro ⟨E, hE, hG, _, _, h⟩
  let : NumberField E := NumberField.of_module_finite K E
  have hu := (finite_unramified K E).mp fun g hg => h g (.inl hg)
  have hr := unramified_degree K E hk hd hu
  change ⊤ ≤ E.fixingSubgroup
  rw [IntermediateField.finrank_eq_one_iff.mp hr, IntermediateField.fixingSubgroup_bot]

end B0193
