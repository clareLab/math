module

public import B0198.Arithmetic.PrincipalDivisors
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] (p : PrimeIdeal K) (e : ℕ)

theorem mem_primePower_of_mul {x y : 𝓞 K} (h : x * y ∈ p.asIdeal ^ (2 * e + 1)) :
    x ∈ p.asIdeal ^ (e + 1) ∨ y ∈ p.asIdeal ^ (e + 1) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hf (z : 𝓞 K) (hz : z ≠ 0) : FiniteMultiplicity p.asIdeal (Ideal.span {z}) :=
    FiniteMultiplicity.of_prime_left p.prime (by simpa)
  rw [← Ideal.dvd_span_singleton, (hf _ (mul_ne_zero hx hy)).pow_dvd_iff_le_multiplicity,
    ← Ideal.span_singleton_mul_span_singleton] at h
  have hm := hf _ (mul_ne_zero hx hy)
  rw [← Ideal.span_singleton_mul_span_singleton] at hm
  rw [multiplicity_mul p.prime hm] at h
  rw [← Ideal.dvd_span_singleton, ← Ideal.dvd_span_singleton,
    (hf x hx).pow_dvd_iff_le_multiplicity, (hf y hy).pow_dvd_iff_le_multiplicity]
  omega

theorem primePower_card (n : ℕ) :
    Nat.card (𝓞 K ⧸ p.asIdeal ^ n) = Ideal.absNorm p.asIdeal ^ n := by
  rw [← Ideal.absNorm_eq_natCard, map_pow]

theorem primePower_finite (n : ℕ) : Finite (𝓞 K ⧸ p.asIdeal ^ n) :=
  Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero _ p.prime.ne_zero)

theorem residue_square_index :
    (powMonoidHom 2 : (𝓞 K ⧸ p.asIdeal ^ (2 * e + 1))ˣ →*
      (𝓞 K ⧸ p.asIdeal ^ (2 * e + 1))ˣ).range.index ≤
        2 * Ideal.absNorm p.asIdeal ^ e := by
  let R := 𝓞 K ⧸ p.asIdeal ^ (2 * e + 1)
  let A := 𝓞 K ⧸ p.asIdeal ^ (e + 1)
  have := primePower_finite p (2 * e + 1)
  have := primePower_finite p (e + 1)
  let h : p.asIdeal ^ (2 * e + 1) ≤ p.asIdeal ^ (e + 1) :=
    Ideal.pow_le_pow_right (by omega)
  let f : R →+* A := Ideal.Quotient.factor h
  let g := f.toAddMonoidHom
  have hc : Nat.card g.ker = Ideal.absNorm p.asIdeal ^ e := by
    have hh := AddSubgroup.card_ker_mul_card_of_surjective (f := g)
      (Ideal.Quotient.factor_surjective h)
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card A from Nat.card_pos)
    rw [hh]
    unfold A R
    rw [primePower_card, primePower_card, ← pow_add, show e + (e + 1) = 2 * e + 1 by omega]
  let d := (powMonoidHom 2 : Rˣ →* Rˣ)
  have he (z : d.ker) : f z.val.val = 1 ∨ f z.val.val = -1 := by
    have hz : z.val.val ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val]
      exact congrArg Units.val (show z.val ^ 2 = 1 from z.property)
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.val.val
    rw [← hx, ← map_pow, ← map_one (Ideal.Quotient.mk _),
      Ideal.Quotient.mk_eq_mk_iff_sub_mem,
      show x ^ 2 - 1 = (x - 1) * (x + 1) by ring] at hz
    rw [← hx]
    change Ideal.Quotient.mk _ x = 1 ∨ Ideal.Quotient.mk _ x = -1
    rw [Ideal.Quotient.mk_eq_one_iff_sub_mem, ← map_one (Ideal.Quotient.mk _), ← map_neg,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem, sub_neg_eq_add]
    exact mem_primePower_of_mul p e hz
  let F (i : Bool × g.ker) : R := (if i.1 then 1 else -1) + i.2.val
  have hr : Set.range (fun z : d.ker => z.val.val) ⊆ Set.range F := by
    rintro _ ⟨z, rfl⟩
    rcases he z with h | h
    · exact ⟨(true, ⟨z.val.val - 1, show f _ = 0 by rw [map_sub, h, map_one, sub_self]⟩),
        by simp [F]⟩
    · exact ⟨(false, ⟨z.val.val - -1, show f _ = 0 by rw [map_sub, h, map_neg, map_one,
        sub_self]⟩), by simp [F]⟩
  have hi : Function.Injective (fun z : d.ker => z.val.val) :=
    fun _ _ he => Subtype.ext (Units.ext he)
  have hh := Nat.card_le_card_of_injective (fun z : d.ker => (hr (Set.mem_range_self z)).choose)
    (fun z w h => hi (by
      exact (hr (Set.mem_range_self z)).choose_spec.symm.trans
        ((congrArg F h).trans (hr (Set.mem_range_self w)).choose_spec)))
  rw [Subgroup.index_range, ← hc]
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] using hh

end B0198.Arithmetic
