module

public import B0198.RamifiedCharacters.Arithmetic.InertiaDivisibility
public import B0198.RamifiedCharacters.Arithmetic.RestrictedKummer
import B0198.Arithmetic.PrincipalDivisors

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped nonZeroDivisors

theorem ideal_pair_character : Statements.IdealPairCharacter := by
  intro K L _ _ _ _ _ _ _ I J eq
  obtain ⟨c, hc⟩ := QuotientGroup.eq.mp eq
  have he : ClassGroup.mk0 I * c ^ 2 = ClassGroup.mk0 J := eq_inv_mul_iff_mul_eq.mp hc
  obtain ⟨D, hd⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 I * c)⁻¹
  let M := I * J * D ^ 2
  have pr : M.val.IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff M.property).mp
    change ClassGroup.mk0 M = 1
    unfold M
    rw [map_mul, map_mul, map_pow, hd, ← he, inv_pow, mul_pow, ← mul_assoc, ← sq,
      mul_inv_cancel]
  obtain ⟨a, ha⟩ := pr.principal
  change M.val = Ideal.span {a} at ha
  have na : a ≠ 0 := fun h =>
    nonZeroDivisors.coe_ne_zero M (ha.trans (Ideal.span_singleton_eq_bot.mpr h))
  let b := Units.mk0 (algebraMap (𝓞 K) K a) (by simpa using na)
  obtain ⟨χ, z, hz, eqz⟩ := character_of_root (L := L) b
  refine ⟨D, a, na, ha.symm, z, χ, hz, eqz, ?_⟩
  intro p P odd prime lies
  have iff : (∀ g ∈ P.inertia Gal(L/K), χ.val g = 0) ↔ (2 : ℤ) ∣ ord p b := by
    constructor
    · exact fun h => inertia_divisibility K L p P prime lies 2 (by decide) b z hz
        fun g hg => (eqz g).mpr (h g hg)
    exact fun h g hg => (eqz g).mp (unramified_square_root K L p P odd prime lies b h z hz g hg)
  have hn : I.val * J.val * D.val ^ 2 ≠ 0 := nonZeroDivisors.coe_ne_zero M
  have heq : Ideal.span {a} = I.val * J.val * D.val ^ 2 := ha.symm
  rw [iff, ord_integral p a na, heq, multiplicity_mul p.prime
    (FiniteMultiplicity.of_prime_left p.prime hn), multiplicity_pow p.prime]
  omega

theorem prime_pair_character : Statements.PrimePairCharacter := by
  classical
  intro K L _ _ _ _ _ _ _ p q _ _ ne eq
  obtain ⟨D, a, na, ha, z, χ, hz, he, spec⟩ :=
    ideal_pair_character K L (primeIntegralIdeal p) (primeIntegralIdeal q) eq
  refine ⟨χ, ?_⟩
  intro r P odd prime lies
  have h := spec r P odd prime lies
  have hn := mul_ne_zero p.prime.ne_zero q.prime.ne_zero
  change (∀ g ∈ P.inertia Gal(L/K), χ.val g = 0) ↔
    2 ∣ multiplicity r.asIdeal (p.asIdeal * q.asIdeal) at h
  rw [multiplicity_mul r.prime (FiniteMultiplicity.of_prime_left r.prime hn),
    prime_multiplicity, prime_multiplicity] at h
  have e := not_congr h
  push Not at e
  rw [e]
  by_cases ep : r = p
  · subst r
    simp [ne]
  by_cases eq' : r = q
  · simp [eq', ne.symm]
  simp [ep, eq']

end B0198.RamifiedCharacters
