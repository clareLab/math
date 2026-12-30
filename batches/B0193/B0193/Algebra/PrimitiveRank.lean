module

public import B0193.Algebra.CyclotomicPolynomial
public import B0193.Algebra.Parameters
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

variable (p : ℕ) [Fact p.Prime] {R M : Type} [CommRing R] [Algebra (PadicInt p) R]
  [AddCommGroup M] [Module (PadicInt p) M] [Module.Finite (PadicInt p) M]

theorem exists_nontorsion [Infinite M] :
    ∃ x : M, ∀ a : PadicInt p, a ≠ 0 → a • x ≠ 0 := by
  let q : PrimeSpectrum (PadicInt p) := ⟨⊥, inferInstance⟩
  have hq : q ∈ Module.support (PadicInt p) M := by
    by_contra hn
    have : Finite M := by
      apply finite_of_maximal_support (R := PadicInt p)
      intro P hp
      have h : P.asIdeal ≠ ⊥ := fun he => hn
        ((show P = q from PrimeSpectrum.ext he) ▸ hp)
      exact IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal h)
    exact (inferInstance : Infinite M).false
  exact Module.mem_support_iff'.mp hq

theorem positive_rank [Infinite M] :
    1 ≤ Module.finrank (PadicInt p) M := by
  obtain ⟨x, hx⟩ := exists_nontorsion p (M := M)
  let f := LinearMap.toSpanSingleton (PadicInt p) M x
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun a ha => by_contra fun hn => hx a hn ha
  simpa using f.finrank_le_finrank_of_injective hf

variable [Module R M] [IsScalarTower (PadicInt p) R M]

theorem rank_of_polynomial (f : Polynomial (PadicInt p)) (hm : f.Monic)
    (hi : Irreducible f) (x : R) [Infinite M]
    (h : ∀ y : M, Polynomial.aeval x f • y = 0) :
    f.natDegree ≤ Module.finrank (PadicInt p) M := by
  obtain ⟨y, hy⟩ := exists_nontorsion p (M := M)
  let g := LinearMap.toSpanSingleton R M y
  let I := LinearMap.ker g
  let π := Ideal.Quotient.mkₐ (PadicInt p) I
  have he : Polynomial.aeval (π x) f = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show g _ = 0 from h y)
  let A := AdjoinRoot f
  have : IsDomain A := AdjoinRoot.isDomain_of_prime hi.prime
  have : Module.Finite (PadicInt p) A := hm.finite_adjoinRoot
  let u : A →ₐ[PadicInt p] (R ⧸ I) :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId _ _) (π x) he
  have hu : Function.Injective u := by
    apply (RingHom.injective_iff_ker_eq_bot u.toRingHom).mpr
    by_contra hn
    have hne := Ideal.under_ne_bot (PadicInt p) hn
    obtain ⟨a, ha, ha0⟩ := IsConcreteLE.not_le_iff_exists.mp (mt eq_bot_iff.mpr hne)
    apply hy a ha0
    change u (algebraMap (PadicInt p) A a) = 0 at ha
    rw [u.commutes, IsScalarTower.algebraMap_apply (PadicInt p) R (R ⧸ I)] at ha
    have hz : algebraMap (PadicInt p) R a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ha
    change algebraMap (PadicInt p) R a • y = 0 at hz
    rwa [algebraMap_smul] at hz
  let v : (R ⧸ I) →ₗ[R] M := g.range.subtype.comp g.quotKerEquivRange.toLinearMap
  have hv : Function.Injective v := g.range.subtype_injective.comp g.quotKerEquivRange.injective
  let w := (v.restrictScalars (PadicInt p)).comp u.toLinearMap
  have hd := w.finrank_le_finrank_of_injective (hv.comp hu)
  rwa [show Module.finrank (PadicInt p) A = f.natDegree from
    (AdjoinRoot.powerBasis' hm).finrank] at hd

theorem primitive_rank (n : ℕ) (u : R) [Infinite M]
    (h : ∀ y : M, cyclotomicValue p n u • y = 0) :
    p ^ n * (p - 1) ≤ Module.finrank (PadicInt p) M := by
  rw [← translated_degree p n]
  exact rank_of_polynomial p _ (translated_monic p n) (translated_irreducible p n)
    (u - 1) (by rwa [eval_translated])

end B0193
