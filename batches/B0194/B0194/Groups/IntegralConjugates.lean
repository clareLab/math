module

public import B0194.Groups.BoundedRoots
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Minpoly.IsConjRoot

@[expose] public noncomputable section

namespace B0194

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  {L : Type*} [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
  [FiniteDimensional K L] [Normal K L]
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

theorem finite_integral_conjugates
    (hf : ∀ a : Γ, {x : R | v (algebraMap R L x) ≤ a}.Finite) (b : Γ) :
    {x : L | IsIntegral R x ∧ ∀ σ : L ≃ₐ[K] L, v (σ x) ≤ b}.Finite := by
  refine (finite_roots_of_bounded_conjugates v _ hf (le_max_left 1 b)
    (Module.finrank K L)).subset ?_
  rintro x ⟨hx, h⟩
  have he := minpoly.isIntegrallyClosed_eq_field_fractions' K hx
  have hm := minpoly.monic hx
  have he' : (minpoly R x).map (algebraMap R L) =
      (minpoly K x).map (algebraMap K L) := by
    rw [he, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  refine ⟨minpoly R x, hm, ?_, ?_, ?_, ?_⟩
  · rw [← hm.natDegree_map (algebraMap R K), ← he]
    exact minpoly.natDegree_le x
  · rw [he']
    exact Normal.splits (inferInstance : Normal K L) x
  · intro y hy
    rw [he'] at hy
    have hc : IsConjRoot K x y :=
      (isConjRoot_iff_mem_minpoly_aroots (IsIntegral.of_finite K x)).mpr hy
    obtain ⟨σ, rfl⟩ := hc.symm.exists_algEquiv
    exact (h σ).trans (le_max_right _ _)
  rw [IsRoot, eval_map_algebraMap]
  exact minpoly.aeval R x

theorem finite_integral_conjugates_of_bounds
    (hf : ∀ a : Γ, {x : R | v (algebraMap R L x) ≤ a}.Finite) (b : (L ≃ₐ[K] L) → Γ) :
    {x : L | IsIntegral R x ∧ ∀ σ : L ≃ₐ[K] L, v (σ x) ≤ b σ}.Finite := by
  classical
  have : Nonempty (L ≃ₐ[K] L) := ⟨AlgEquiv.refl⟩
  obtain ⟨σ, _, hσ⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  refine (finite_integral_conjugates K v hf (b σ)).subset ?_
  rintro x ⟨hx, h⟩
  exact ⟨hx, fun τ => (h τ).trans (hσ τ (Finset.mem_univ _))⟩

end B0194
