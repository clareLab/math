module

public import B0198.Arithmetic.Valuations
public import Mathlib.NumberTheory.NumberField.ClassNumber

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem ord_integral (p : PrimeIdeal K) (x : 𝓞 K) (hx : x ≠ 0) :
    ord p (Units.mk0 (algebraMap (𝓞 K) K x) (by simpa using hx)) =
      (multiplicity p.asIdeal (Ideal.span {x}) : ℤ) := by
  have he := ord_valuation p (Units.mk0 (algebraMap (𝓞 K) K x) (by simpa using hx))
  rw [Units.val_mk0, valuation_of_algebraMap, intValuation_eq_exp_neg_multiplicity p hx,
    exp_inj, neg_inj] at he
  exact he.symm

theorem prime_multiplicity (p q : PrimeIdeal K) :
    multiplicity q.asIdeal p.asIdeal = if q = p then 1 else 0 := by
  split
  · subst q
    exact multiplicity_self (FiniteMultiplicity.of_prime_left p.prime p.prime.ne_zero)
  · rename_i h
    refine multiplicity_eq_zero_of_not_dvd fun hd => h ?_
    exact HeightOneSpectrum.ext (p.isMaximal.eq_of_le q.isPrime.ne_top
      (Ideal.le_of_dvd hd)).symm

theorem principalOutsideFinite : Statements.PrincipalOutsideFinite := by
  intro K _ _ S
  choose I hI using (ClassGroup.mk0_surjective (R := 𝓞 K))
  let F (c : ClassGroup (𝓞 K)) :=
    (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero (I c))).toFinset
  let T := S ∪ Finset.univ.biUnion F
  refine ⟨T, Finset.subset_union_left, ?_⟩
  intro p _
  let P : IntegralIdeal K := ⟨p.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr p.prime.ne_zero⟩
  let c := (ClassGroup.mk0 P)⁻¹
  have h : (P * I c).val.IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (P * I c).property).mp
    change ClassGroup.mk0 (P * I c) = 1
    rw [map_mul, hI, mul_inv_cancel]
  obtain ⟨x, hx⟩ := h.principal
  change (P * I c).val = Ideal.span {x} at hx
  have hx0 : x ≠ 0 := by
    intro he
    exact nonZeroDivisors.coe_ne_zero (P * I c)
      (hx.trans (Ideal.span_singleton_eq_bot.mpr he))
  refine ⟨Units.mk0 (algebraMap (𝓞 K) K x) (by simpa using hx0), ?_⟩
  intro q hq
  have hn : ¬ q.asIdeal ∣ (I c).val := by
    intro hd
    exact hq (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_univ _, (Set.Finite.mem_toFinset _).mpr hd⟩))
  rw [ord_integral q x hx0, ← hx, Submonoid.coe_mul,
    multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime
      (nonZeroDivisors.coe_ne_zero (P * I c))), multiplicity_eq_zero_of_not_dvd hn,
      add_zero]
  change (multiplicity q.asIdeal p.asIdeal : ℤ) = _
  rw [prime_multiplicity]
  split <;> simp

end B0198.Arithmetic
