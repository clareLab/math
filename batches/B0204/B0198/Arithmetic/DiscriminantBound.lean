module

public import B0198.Arithmetic.DiscriminantSupport
public import B0198.Arithmetic.PowerClasses
public import B0198.Arithmetic.IdealLattice

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem exists_dyadic_set (K : Type*) [Field K] [NumberField K] :
    ∃ S : Finset (PrimeIdeal K), ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ↔ p ∈ S := by
  have hn : Ideal.span {(2 : 𝓞 K)} ≠ (0 : Ideal (𝓞 K)) :=
    fun h => (by simpa using Ideal.span_singleton_eq_bot.mp h)
  refine ⟨(Ideal.finite_factors hn).toFinset, fun p => ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact Ideal.dvd_span_singleton.symm

theorem norm_dvd_discriminant (a : Kˣ) (p : PrimeIdeal K)
    (hp : (2 : 𝓞 K) ∉ p.asIdeal) (ha : ¬ Even (ord p a)) :
    Ideal.absNorm p.asIdeal ∣ discriminantNorm (QuotientGroup.mk a) := by
  let d := fun q : PrimeIdeal K =>
    discriminantExponent q (localClass (q.adicCompletion K) (QuotientGroup.mk a))
  have hd : d p = 1 := by
    rw [Int.even_iff] at ha
    unfold d
    rw [discriminantExponent_odd p a hp]
    omega
  let f := fun q : PrimeIdeal K => Ideal.absNorm q.asIdeal ^ d q
  let t := ((discriminantExponents K).2 a).1.toFinset
  have ht : p ∈ t := (Set.Finite.mem_toFinset _).mpr (show d p ≠ 0 by omega)
  have he : discriminantNorm (QuotientGroup.mk a) = ∏ q ∈ t, f q := by
    apply finprod_eq_prod_of_mulSupport_subset f
    intro q hq
    exact (Set.Finite.mem_toFinset _).mpr (show d q ≠ 0 from fun h => hq (by simp [f, h]))
  rw [he]
  simpa only [f, hd, pow_one] using dvd_prod_of_mem f ht

theorem finiteDiscriminantSublevels : Statements.FiniteDiscriminantSublevels := by
  intro K _ _ X
  obtain ⟨S, hS⟩ := exists_dyadic_set K
  refine (finitePowerClasses K 2 (by decide) (S ∪ primesUpTo K X)).subset ?_
  intro x hx
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨a, rfl, ?_⟩
  intro p hp
  have h : p ∉ S := fun h => hp (mem_union_left _ h)
  change (2 : ℤ) ∣ ord p a
  rw [← even_iff_two_dvd]
  by_contra ha
  have hd := norm_dvd_discriminant a p (mt (hS p).mp h) ha
  have hpos := (discriminantSupport K S (fun q => (hS q).mp) a).1
  have hn : Ideal.absNorm p.asIdeal ≤ X := (Nat.le_of_dvd hpos hd).trans hx
  apply hp
  apply mem_union_right
  rw [mem_primesUpTo (by positivity)]
  unfold primeNorm
  exact_mod_cast hn

end B0198.Arithmetic
