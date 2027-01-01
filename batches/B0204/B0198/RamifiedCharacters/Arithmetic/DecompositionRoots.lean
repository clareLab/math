module

public import B0198.RamifiedCharacters.Arithmetic.TameQuotient
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

theorem decomposition_roots {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] {p : PrimeIdeal F} {P : Ideal (𝓞 L)}
    (odd : (2 : 𝓞 F) ∉ p.asIdeal) (prime : P.IsPrime) (lies : P.LiesOver p.asIdeal)
    {m d : ℕ} (card : Nat.card (𝓞 F ⧸ p.asIdeal) = 2 ^ m * d + 1)
    (ζ : Lˣ) (hz : ζ ^ (2 ^ m : ℕ) = 1) (g : MulAction.stabilizer Gal(L/F) P) :
    g.val • ζ = ζ := by
  obtain ⟨φ, act⟩ := absolute_frobenius F L p P prime lies
  rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
  have pow : ζ.val ^ (2 ^ m) = 1 := by rw [← Units.val_pow_eq_pow_val, hz, Units.val_one]
  have fix := frobenius_root prime odd φ _ act pow
  rw [card, pow_succ, pow_mul, pow, one_pow, one_mul] at fix
  have int : IsIntegral ℤ ζ.val := IsIntegral.of_pow (by positivity : 0 < 2 ^ m)
    (by rw [pow]; exact isIntegral_one)
  let a : 𝓞 L := ⟨ζ.val, int⟩
  obtain ⟨k, hk⟩ := finite_frobenius_approximation prime lies
    (MulAction.mem_stabilizer_iff.mp g.property) act {a}
  have eq := hk a (Finset.mem_singleton_self _)
  have he : φ ^ k • a = a := MulAction.mem_stabilizer_iff.mp
    ((MulAction.stabilizer Gal(L/F) a).pow_mem
      (MulAction.mem_stabilizer_iff.mpr (RingOfIntegers.ext fix)) k)
  rw [he] at eq
  have hg : (g.val • a) ^ (2 ^ m) = 1 := RingOfIntegers.ext
    (show (g.val ζ.val) ^ (2 ^ m) = 1 by rw [← map_pow, pow, map_one])
  exact Units.ext (congrArg Subtype.val
    (reduction_injective prime odd m hg (RingOfIntegers.ext pow) eq))

end B0198.RamifiedCharacters
