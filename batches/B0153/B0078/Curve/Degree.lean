module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.Flat.TorsionFree
public import B0078.Curve.Places

@[expose] public section

open Polynomial Module UniqueFactorizationMonoid
open scoped nonZeroDivisors WithZero

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain

lemma finiteDimensional_quotient {I : Ideal R} (hI : I ≠ ⊥) : FiniteDimensional ℂ (R ⧸ I) :=
  Module.Finite.equiv (Ideal.quotientEquivDirectSum ℂ basis hI).symm

lemma finrank_quotient_span {a : R} (ha : a ≠ 0) : finrank ℂ (R ⧸ Ideal.span {a}) = degN a :=
  finrank_quotient_span_eq_natDegree_norm basis ha

lemma finrank_quotient_pow (v : HeightOneSpectrum R) (e : ℕ) :
    finrank ℂ (R ⧸ v.asIdeal ^ e) = e := by
  induction e with
  | zero =>
    have : Subsingleton (R ⧸ v.asIdeal ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
    exact finrank_zero_of_subsingleton
  | succ e ih =>
    have hne : v.asIdeal ^ (e + 1) ≠ ⊥ := pow_ne_zero _ v.ne_bot
    have := finiteDimensional_quotient hne
    have hle : v.asIdeal ^ (e + 1) ≤ v.asIdeal ^ e := Ideal.pow_le_pow_right (Nat.le_succ e)
    let π : (R ⧸ v.asIdeal ^ (e + 1)) →ₗ[ℂ] (R ⧸ v.asIdeal ^ e) :=
      (Ideal.Quotient.factorₐ ℂ hle).toLinearMap
    have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective hle
    obtain ⟨a, ha, ha'⟩ : ∃ a ∈ v.asIdeal ^ e, a ∉ v.asIdeal ^ (e + 1) :=
      IsConcreteLE.exists_of_lt (Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top
        (Nat.lt_succ_self e))
    have ha0 : a ≠ 0 := fun h => ha' (h ▸ Submodule.zero_mem _)
    have hsup : v.asIdeal ^ (e + 1) ⊔ Ideal.span {a} = v.asIdeal ^ e := by
      rw [Ideal.irreducible_pow_sup ((Ideal.span_singleton_eq_bot).not.mpr ha0) v.irreducible,
        Ideal.count_normalizedFactors_eq ((Ideal.span_singleton_le_iff_mem _).mpr ha)
          (by rwa [Ideal.span_singleton_le_iff_mem]), min_eq_left (Nat.le_succ e)]
    have hker : LinearMap.ker π = Submodule.span ℂ {Ideal.Quotient.mk (v.asIdeal ^ (e + 1)) a} := by
      apply le_antisymm
      · intro z hz
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        have hb : b ∈ v.asIdeal ^ e := by
          rw [LinearMap.mem_ker] at hz
          exact Ideal.Quotient.eq_zero_iff_mem.mp hz
        rw [← hsup] at hb
        obtain ⟨w, hw, s, hs, rfl⟩ := Submodule.mem_sup.mp hb
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hs
        obtain ⟨c, hc⟩ := exists_sub_mem_asIdeal v r
        refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
        rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, Ideal.Quotient.eq]
        have : r * a - algebraMap ℂ R c * a ∈ v.asIdeal ^ (e + 1) := by
          rw [← sub_mul, pow_succ']
          exact Ideal.mul_mem_mul hc ha
        have h2 := Submodule.add_mem _ hw this
        convert Submodule.neg_mem _ h2 using 1
        ring
      · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have hmk : Ideal.Quotient.mk (v.asIdeal ^ (e + 1)) a ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    have h1 := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top, ih, hker, finrank_span_singleton hmk] at h1
    omega

lemma finrank_quotient {I : Ideal R} (hI : I ≠ ⊥) :
    finrank ℂ (R ⧸ I) = Multiset.card (normalizedFactors I) := by
  classical
  let e := IsDedekindDomain.quotientEquivPiFactors hI
  let e' : (R ⧸ I) ≃ₐ[ℂ] ∀ P : (factors I).toFinset,
      R ⧸ (P : Ideal R) ^ (Multiset.count (P : Ideal R) (factors I)) :=
    AlgEquiv.ofRingEquiv (f := e) fun c => by
      funext P
      rw [← Ideal.Quotient.mk_algebraMap, Pi.algebraMap_apply, ← Ideal.Quotient.mk_algebraMap]
      rfl
  have hP (P : (factors I).toFinset) : (P : Ideal R) ≠ ⊥ ∧ (P : Ideal R).IsPrime := by
    have hmem := Multiset.mem_toFinset.mp P.2
    have hprime := prime_of_factor _ hmem
    exact ⟨hprime.ne_zero, Ideal.isPrime_of_prime hprime⟩
  have (P : (factors I).toFinset) :
      Module.Finite ℂ (R ⧸ (P : Ideal R) ^ (Multiset.count (P : Ideal R) (factors I))) :=
    finiteDimensional_quotient (pow_ne_zero _ (hP P).1)
  rw [e'.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  have hterm (P : (factors I).toFinset) :
      finrank ℂ (R ⧸ (P : Ideal R) ^ (Multiset.count (P : Ideal R) (factors I))) =
        Multiset.count (P : Ideal R) (factors I) :=
    finrank_quotient_pow ⟨P, (hP P).2, (hP P).1⟩ _
  simp_rw [hterm]
  rw [Finset.sum_coe_sort (factors I).toFinset (fun P => Multiset.count P (factors I)),
    Multiset.toFinset_sum_count_eq, factors_eq_normalizedFactors]

end Curve

end

end B0078
