module

public import B0198.RamifiedCharacters.Arithmetic.FrobeniusOnRadicals
public import B0198.RamifiedCharacters.Arithmetic.InertiaDivisibility
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {p : PrimeIdeal F} {P : Ideal (𝓞 L)} {u : Fˣ}

theorem primitive_radical (prime : P.IsPrime) (lies : P.LiesOver p.asIdeal)
    (hu : ¬ (2 : ℤ) ∣ ord p u) :
    ∃ τ ∈ P.inertia Gal(L/F), ∀ n : ℕ, ∀ y : L, y ^ (2 ^ n) = algebraMap F L u.val →
      IsPrimitiveRoot (τ y / y) (2 ^ n) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L u.val) zero_lt_two
  have ex : ¬ ∀ g ∈ P.inertia Gal(L/F), g z = z := by
    intro h
    apply hu
    exact_mod_cast inertia_divisibility F L p P prime lies 2 (by decide) u z hz h
  push Not at ex
  obtain ⟨τ, ht, moved⟩ := ex
  refine ⟨τ, ht, fun n y hy => ?_⟩
  have he := radical_quotient hy (radical_image hy τ)
  obtain ⟨m, le, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one he)
  rw [IsPrimitiveRoot.iff_orderOf, eq]
  by_contra hn
  have lt : m < n := lt_of_le_of_ne le (fun h => hn (congrArg (2 ^ ·) h))
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
  have dv : orderOf (τ y / y) ∣ 2 ^ (m + r) := by rw [eq, pow_add]; exact dvd_mul_right _ _
  have one := orderOf_dvd_iff_pow_eq_one.mp dv
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (radical_ne_zero hy)), ← map_pow] at one
  have sq : (y ^ (2 ^ (m + r))) ^ 2 = z ^ 2 := by
    rw [← pow_mul, ← pow_succ, show m + r + 1 = n by omega, hy, hz]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
  · rw [e] at one
    exact moved one
  rw [e, map_neg, neg_inj] at one
  exact moved one

end B0198.RamifiedCharacters
