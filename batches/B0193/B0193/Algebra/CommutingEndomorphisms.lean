module

public import B0193.Algebra.ContinuousSeriesAction
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

public section

namespace B0193

open MvPolynomial MvPowerSeries.WithPiTopology
open scoped IsMulCommutative

variable {R σ M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem polynomial_module (T : σ → Module.End R M) (h : ∀ i j, Commute (T i) (T j)) :
    ∃ μ : Module (MvPolynomial σ R) M, letI := μ
      (∀ a : R, ∀ x : M, (C a : MvPolynomial σ R) • x = a • x) ∧
      ∀ i : σ, ∀ x : M, (X i : MvPolynomial σ R) • x = T i x := by
  let A := Algebra.adjoin R (Set.range T)
  let : IsMulCommutative A := Algebra.isMulCommutative_adjoin R (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact h i j)
  let u : σ → A := fun i => ⟨T i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let f : MvPolynomial σ R →ₐ[R] Module.End R M := A.val.comp (aeval u)
  refine ⟨Module.compHom M f.toRingHom, ?_, ?_⟩
  · intro a x
    change f (C a) x = a • x
    rw [show C a = algebraMap R (MvPolynomial σ R) a from rfl, f.commutes]
    rfl
  · intro i x
    change A.val (aeval u (X i)) x = T i x
    rw [aeval_X]
    rfl

omit [Module R M] in
theorem series_smul_of_generators [Module (MvPolynomial σ R) M]
    [Module (MvPowerSeries σ R) M]
    (hc : ∀ a : R, ∀ x : M, (MvPowerSeries.C a : MvPowerSeries σ R) • x =
      (C a : MvPolynomial σ R) • x)
    (hx : ∀ i : σ, ∀ x : M, (MvPowerSeries.X i : MvPowerSeries σ R) • x =
      (X i : MvPolynomial σ R) • x)
    (f : MvPolynomial σ R) (x : M) : (f : MvPowerSeries σ R) • x = f • x := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C a => rw [coe_C, hc]
  | add f g hf hg => rw [coe_add, add_smul, hf, hg, add_smul]
  | mul_X f i hf => rw [coe_mul, coe_X, mul_smul, hx, hf, mul_smul]

end B0193
