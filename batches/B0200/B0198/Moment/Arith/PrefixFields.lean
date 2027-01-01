module

public import B0198.Moment.Arith.ResidueAction
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment

variable {D : Datum}

theorem le_fixingSubgroup_fixedField (H : Subgroup Gal(D.L/D.F)) :
    H ≤ (IntermediateField.fixedField H).fixingSubgroup :=
  (IntermediateField.le_fixedField_iff_le_fixingSubgroup H _).mp le_rfl

theorem residualField_le_prefixField (d : LowDatum D) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k) :
    residualField D d.lattice ≤ prefixField d η f :=
  (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr
    (Subgroup.closure_le _ |>.mpr fun _ hg => And.left hg)

theorem inertia_le_residualField {q : PrimeIdeal D.F} (hq : q ∉ D.S) (T : Set (Space D.n)) :
    (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ (residualField D T).fixingSubgroup := by
  intro g hg
  have hρ : D.ρ g = 1 := D.unram q hq _ (B0198.RamifiedCharacters.primeAbove_spec q).1
    (B0198.RamifiedCharacters.primeAbove_spec q).2 g hg
  refine le_fixingSubgroup_fixedField _ (Subgroup.subset_closure ?_)
  show ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1
  intro y _
  have hy : D.ρ g y = y := by
    rw [hρ]
    rfl
  rw [hy, sub_self]
  exact zero_mem _

theorem prefixField_unramified (d : LowDatum D) {k : ℕ} (E : Set Gal(D.L/D.F))
    (P : Fin k → PrimeIdeal D.F × PrimeIdeal D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hηr : ∀ i (q : PrimeIdeal D.F), q ∉ enlargedSet D → (∀ j, q ≠ (P j).1 ∧ q ≠ (P j).2) →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), η i g = 0)
    (hf : PrefixProblem d E P η f) (q : PrimeIdeal D.F) (hq : q ∉ enlargedSet D)
    (hqP : ∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) :
    (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ (prefixField d η f).fixingSubgroup := by
  intro g hg
  have hqS : q ∉ D.S := fun h => hq ((isEnlargedAll D).1 h)
  refine le_fixingSubgroup_fixedField _ (Subgroup.subset_closure ?_)
  show g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ i, η i g = 0) ∧ f g = 0
  exact ⟨inertia_le_residualField hqS d.lattice hg, fun i => hηr i q hq hqP g hg,
    hf.2.2.2.2.1 q hq hqP g hg⟩

end B0198.Moment.Arith
