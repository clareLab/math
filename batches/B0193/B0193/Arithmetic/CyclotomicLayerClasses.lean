module

public import B0193.Arithmetic.FiniteLayerClasses
public import B0193.Arithmetic.RationalLattices
public import B0193.Arithmetic.GaussianLattices
public import B0193.Arithmetic.EisensteinLattices

public section

namespace B0193

private theorem trivial_primary_classes {p : ℕ} [Fact p.Prime] {K Ω : Type}
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E]
    (he : Subsingleton (unramifiedModule K Ω p E.fixingSubgroup)) :
    letI : NumberField E := NumberField.of_module_finite K E
    Subsingleton (PrimaryClasses p E) := by
  let : NumberField E := NumberField.of_module_finite K E
  obtain ⟨⟨f⟩, _⟩ := finite_layer_classes p K Ω E
  exact ⟨fun x y => f.symm.injective (he.elim _ _)⟩

theorem cyclotomic_layer_classes : Statements.CyclotomicLayerClasses := by
  intro p d hp T
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ _ _ π cπ sπ E _ h
    exact trivial_primary_classes E ((rational_lattices p d Ω π cπ sπ).1 _ h)
  · intro K _ _ _ h Ω _ _ _ π cπ sπ E _ he
    exact trivial_primary_classes E ((gaussian_lattices p d K Ω h π cπ sπ).1 _ he)
  · intro K _ _ _ h Ω _ _ _ π cπ sπ E _ he
    exact trivial_primary_classes E ((eisenstein_lattices p d K Ω h π cπ sπ).1 _ he)

end B0193
