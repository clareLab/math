module

public import B0198.Arithmetic.Defs
public import Mathlib.Topology.Algebra.Valued.LocallyCompact

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open scoped WithZero

variable {K : Type*} [Field K] [NumberField K] (p : PrimeIdeal K)

theorem exists_integral_residue (x : p.adicCompletionIntegers K) :
    ∃ a : 𝓞 K, Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K a) -
      x.val) < 1 := by
  let i := algebraMap K (p.adicCompletion K)
  let v : Valuation (p.adicCompletion K) ℤᵐ⁰ := Valued.v
  have he (y : K) : v (i y) = p.valuation K y := valuedAdicCompletion_eq_valuation' p y
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (p.denseRange_algebraMap K) x.val 1 one_pos
  rw [dist_comm, dist_eq_norm] at hy
  have h : v (i y - x.val) < 1 := Valued.toNormedField.norm_lt_one_iff.mp hy
  have hy' : p.valuation K y ≤ 1 := by
    rw [← he, ← sub_add_cancel (i y) x.val]
    exact (v.map_add _ _).trans (max_le h.le x.property)
  obtain ⟨a, ha⟩ := p.exists_valuation_sub_lt_of_integer hy' 1
  change p.valuation K (algebraMap (𝓞 K) K a - y) < 1 at ha
  rw [← he, map_sub] at ha
  refine ⟨a, ?_⟩
  change v (i _ - x.val) < 1
  rw [← sub_add_sub_cancel _ (i y)]
  exact (v.map_add _ _).trans_lt (max_lt ha h)

theorem finite_residueField :
    Finite (ResidueField (p.adicCompletionIntegers K)) := by
  let A := p.adicCompletionIntegers K
  let f := (residue A).comp (algebraMap (𝓞 K) A)
  have he (x : A) : residue A x = 0 ↔ Valued.v x.val < 1 := by
    rw [residue_eq_zero_iff]
    exact Valuation.mem_maximalIdeal_iff (p.adicCompletion K) Valued.v
  have h : ∀ a ∈ p.asIdeal, f a = 0 := by
    intro a ha
    apply (he _).mpr
    change Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K a)) < 1
    exact (valuedAdicCompletion_eq_valuation' p _).trans_lt
      ((p.valuation_lt_one_iff_mem (K := K) a).mpr ha)
  have : Finite (𝓞 K ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  refine Finite.of_surjective (Ideal.Quotient.lift p.asIdeal f h) ?_
  intro z
  obtain ⟨x, rfl⟩ := residue_surjective z
  obtain ⟨a, ha⟩ := exists_integral_residue p x
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  change residue A (algebraMap (𝓞 K) A a) = residue A x
  rw [← sub_eq_zero, ← map_sub, he]
  exact ha

open Valued.integer in
theorem properSpace_adicCompletion : ProperSpace (p.adicCompletion K) := by
  rw [properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField]
  exact ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (p.adicCompletionIntegers K)),
    finite_residueField p⟩

end B0198.Arithmetic
