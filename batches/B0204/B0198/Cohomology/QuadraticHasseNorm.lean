module

public import B0198.Cohomology.QuadraticDeterminant
public import B0198.Cohomology.LocalGlobal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace B0198.Cohomology

open NumberField IsDedekindDomain

theorem quadratic_local_norm {K : Type} [Field K] [NumberField K] (a b : Kˣ) :
    IsLocalTensorNorm K (QuadraticAlgebra K a.val 0) b ↔ LocallyRepresented a b := by
  unfold IsLocalTensorNorm LocallyRepresented
  exact and_congr (forall_congr' fun p => quadraticDeterminant K _ a.val b)
    (forall_congr' fun v => quadraticDeterminant K _ a.val b)

theorem quadraticHasseNorm : Statements.QuadraticHasseNorm := by
  unfold Statements.QuadraticHasseNorm
  rw [show BrauerInjectivity ↔ QuadraticNormPrinciple from localGlobalEquivalence]
  constructor
  · intro h K _ _ a b _ loc
    apply (quadratic_unit_norm a.val b.val b.ne_zero).mpr
    exact h K a b ((quadratic_local_norm a b).mp loc)
  · intro h K _ _ a b loc
    by_cases ha : IsSquare a.val
    · obtain ⟨t, ht⟩ := ha
      have nt : t ≠ 0 := by
        intro e
        exact a.ne_zero (by rw [ht, e, zero_mul])
      refine ⟨(b.val + 1) / 2, (b.val - 1) / (2 * t), ?_⟩
      rw [ht]
      field_simp
      ring
    exact (quadratic_unit_norm a.val b.val b.ne_zero).mp
      (h K a b ha ((quadratic_local_norm a b).mpr loc))

theorem cyclic_obstruction (h : ¬ BrauerInjectivity) :
    ∃ (K L : Type) (_ : Field K) (_ : NumberField K) (_ : Field L) (_ : NumberField L)
      (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (_ : IsCyclic Gal(L/K)) (b : Kˣ), Module.finrank K L = 2 ∧
      IsLocalTensorNorm K L b ∧ ¬ IsUnitNorm K L b := by
  have hn := quadraticHasseNorm
  unfold Statements.QuadraticHasseNorm at hn
  rw [hn] at h
  push Not at h
  obtain ⟨K, _, _, a, b, na, loc, neg⟩ := h
  let L := QuadraticAlgebra K a.val 0
  have : Fact (¬ IsSquare a.val) := ⟨na⟩
  let nf : NumberField L := NumberField.of_module_finite K L
  exact ⟨K, L, inferInstance, inferInstance, inferInstance, nf, inferInstance, inferInstance,
    inferInstance, inferInstance, b, Algebra.IsQuadraticExtension.finrank_eq_two K L, loc, neg⟩

end B0198.Cohomology
