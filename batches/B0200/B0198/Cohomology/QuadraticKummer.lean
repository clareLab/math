module

public import B0198.Cohomology.QuadraticDeterminant
public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.IsKummerNorm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace B0198.Cohomology

open ClassFieldTheory Polynomial

variable {K : Type} [Field K]

theorem quadratic_kummer_equiv (a : Kˣ) :
    Nonempty (QuadraticAlgebra K a.val 0 ≃ₐ[K] KummerAlgebra K 2 a) := by
  let f : K[X] := X ^ 2 - C a.val
  let z := AdjoinRoot.root f
  have hz : z * z = a.val • (1 : AdjoinRoot f) + (0 : K) • z := by
    rw [zero_smul, add_zero, ← sq, ← Algebra.algebraMap_eq_smul_one]
    exact root_X_pow_sub_C_pow 2 a.val
  let g : QuadraticAlgebra K a.val 0 →ₐ[K] AdjoinRoot f :=
    QuadraticAlgebra.lift ⟨z, hz⟩
  have hs : Function.Surjective g :=
    (QuadraticAlgebra.lift_surjective_iff hz).mpr AdjoinRoot.adjoinRoot_eq_top
  have hd : Module.finrank K (AdjoinRoot f) = 2 := by
    change Module.finrank K (K[X] ⧸ Ideal.span {f}) = 2
    rw [finrank_quotient_span_eq_natDegree, show f = X ^ 2 - C a.val from rfl,
      natDegree_X_pow_sub_C]
  have : FiniteDimensional K (AdjoinRoot f) := Module.Finite.of_surjective g.toLinearMap hs
  have eq := (QuadraticAlgebra.finrank_eq_two a.val 0).trans hd.symm
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := g.toLinearMap) eq).mpr hs
  exact ⟨AlgEquiv.ofBijective g ⟨hi, hs⟩⟩

theorem quadratic_kummer_norm (a b : Kˣ) :
    IsKummerNorm K 2 a b ↔ ∃ x y : K, b.val = x ^ 2 - a.val * y ^ 2 := by
  obtain ⟨e⟩ := quadratic_kummer_equiv a
  exact (norm_units_equiv e b.val).symm.trans (quadratic_unit_norm _ _ b.ne_zero)

end B0198.Cohomology
