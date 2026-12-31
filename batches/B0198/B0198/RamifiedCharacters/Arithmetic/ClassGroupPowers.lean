module

public import B0198.RamifiedCharacters.Defs
import B0198.Arithmetic.PrincipalDivisors
import B0198.RamifiedCharacters.Arithmetic.PowerClassBound
import Mathlib.RingTheory.DedekindDomain.Factorization

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped nonZeroDivisors

theorem power_quotient_card (G : Type) [CommGroup G] [Finite G] (n : ℕ) :
    let f := (powMonoidHom n : G →* G)
    Nat.card (G ⧸ f.range) = Nat.card f.ker := by
  intro f
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
  rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup, Subgroup.card_ker_mul_card_range]

variable {K : Type} [Field K] [NumberField K]

theorem ideal_power_injective {n : ℕ} (hn : 0 < n) {I J : Ideal (𝓞 K)}
    (hi : I ≠ ⊥) (hj : J ≠ ⊥) (e : I ^ n = J ^ n) : I = J := by
  have he (p : PrimeIdeal K) : multiplicity p.asIdeal I = multiplicity p.asIdeal J := by
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [← multiplicity_pow p.prime, ← multiplicity_pow p.prime, e]
  exact (Ideal.finprod_heightOneSpectrum_pow_multiplicity hi).symm.trans
    ((finprod_congr fun p => by rw [he p]).trans
      (Ideal.finprod_heightOneSpectrum_pow_multiplicity hj))

theorem class_group_power_bound : Statements.ClassGroupPowerBound := by
  classical
  intro K _ _ n hn G
  let f := (powMonoidHom n : G →* G)
  have rep (c : f.ker) : ∃ I : IntegralIdeal K, ClassGroup.mk0 I = c.val ∧
      ∃ a : 𝓞 K, a ≠ 0 ∧ I.val ^ n = Ideal.span {a} := by
    obtain ⟨I, hi⟩ := ClassGroup.mk0_surjective c.val
    have pr : (I ^ n).val.IsPrincipal := by
      apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
      change ClassGroup.mk0 (I ^ n) = 1
      rw [map_pow, hi]
      exact c.property
    obtain ⟨a, ha⟩ := pr.principal
    change (I ^ n).val = Ideal.span {a} at ha
    exact ⟨I, hi, a, fun h => nonZeroDivisors.coe_ne_zero (I ^ n)
      (ha.trans (Ideal.span_singleton_eq_bot.mpr h)), ha⟩
  choose I hi a na ha using rep
  let b (c : f.ker) := Units.mk0 (algebraMap (𝓞 K) K (a c)) (by simpa using na c)
  have dvd (c : f.ker) (p : PrimeIdeal K) : (n : ℤ) ∣ ord p (b c) := by
    unfold b
    rw [ord_integral p _ (na c), ← ha, multiplicity_pow p.prime, Nat.cast_mul]
    exact dvd_mul_right _ _
  let u (c : f.ker) : powerClasses K n ∅ :=
    ⟨QuotientGroup.mk (b c), b c, rfl, fun p _ => dvd c p⟩
  have inj : Function.Injective u := by
    intro c d h
    obtain ⟨t, ht⟩ := QuotientGroup.eq.mp
      (show QuotientGroup.mk (b c) = (QuotientGroup.mk (b d) :
        Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) from congrArg Subtype.val h)
    have eq : b c * t ^ n = b d := (eq_inv_mul_iff_mul_eq.mp ht)
    obtain ⟨x, y, hy, he⟩ := IsFractionRing.div_surjective (𝓞 K) t.val
    have ny : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
    have nx : x ≠ 0 := by
      intro hx
      exact t.ne_zero (by rw [← he, hx, map_zero, zero_div])
    have e := congrArg Units.val eq
    rw [Units.val_mul, Units.val_pow_eq_pow_val, ← he, div_pow, ← mul_div_assoc,
      div_eq_iff (pow_ne_zero n (by simpa using ny))] at e
    have hxy : x ^ n * a c = y ^ n * a d := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_mul, map_mul, map_pow, map_pow, mul_comm, mul_comm _ (algebraMap _ _ (a d))]
      exact e
    apply Subtype.ext
    rw [← hi, ← hi]
    refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨x, y, nx, ny, ?_⟩
    refine ideal_power_injective hn
      (mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp nx) (nonZeroDivisors.coe_ne_zero _))
      (mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp ny) (nonZeroDivisors.coe_ne_zero _)) ?_
    rw [mul_pow, mul_pow, ha, ha, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hxy]
  have := (power_class_bound K n hn ∅ ∅ (Finset.Subset.refl _)).1
  rw [power_quotient_card]
  exact Nat.card_le_card_of_injective u inj

end B0198.RamifiedCharacters
