module

public import B0198.RamifiedCharacters.Defs

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

theorem reduction_injective {A : Type} [CommRing A] [IsDomain A] {P : Ideal A}
    (prime : P.IsPrime) (odd : (2 : A) ∉ P) (n : ℕ) {x y : A}
    (hx : x ^ (2 ^ n) = 1) (hy : y ^ (2 ^ n) = 1) (eq : x - y ∈ P) : x = y := by
  induction n generalizing x y with
  | zero => simpa using hx.trans hy.symm
  | succ n ih =>
    have nx : x ∉ P := by
      intro h
      exact prime.ne_top (P.eq_top_iff_one.mpr (hx ▸ P.pow_mem_of_mem h _ (by positivity)))
    rw [pow_succ', pow_mul] at hx hy
    have e := ih hx hy (by rw [sq_sub_sq]; exact P.mul_mem_left _ eq)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with r | r
    · exact r
    have z : 2 * x ∈ P := by rw [two_mul, r]; simpa [r, sub_eq_add_neg] using eq
    exact (nx ((prime.mem_or_mem z).resolve_left odd)).elim

variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem frobenius_root {P : Ideal (𝓞 L)} (prime : P.IsPrime) (odd : (2 : 𝓞 L) ∉ P)
    (φ : Gal(L/F)) (q : ℕ) (act : ∀ x : 𝓞 L, φ • x - x ^ q ∈ P)
    {n : ℕ} {ζ : L} (h : ζ ^ (2 ^ n) = 1) : φ ζ = ζ ^ q := by
  have int : IsIntegral ℤ ζ := IsIntegral.of_pow (by positivity : 0 < 2 ^ n)
    (by rw [h]; exact isIntegral_one)
  let x : 𝓞 L := ⟨ζ, int⟩
  have e : x ^ (2 ^ n) = 1 := RingOfIntegers.ext h
  have a : (φ • x) ^ (2 ^ n) = 1 := RingOfIntegers.ext
    (show (φ ζ) ^ (2 ^ n) = 1 by rw [← map_pow, h, map_one])
  have b : (x ^ q) ^ (2 ^ n) = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, e, one_pow]
  exact congrArg Subtype.val (reduction_injective prime odd n a b (act x))

theorem inertia_root {P : Ideal (𝓞 L)} (prime : P.IsPrime) (odd : (2 : 𝓞 L) ∉ P)
    {τ : Gal(L/F)} (ht : τ ∈ P.inertia Gal(L/F)) {n : ℕ} {ζ : L}
    (h : ζ ^ (2 ^ n) = 1) : τ ζ = ζ := by
  simpa only [pow_one] using frobenius_root prime odd τ 1
    (fun x => by rw [pow_one]; exact ht x) h

theorem radical_quotient {u : Fˣ} {n : ℕ} {y z : L}
    (hy : y ^ n = algebraMap F L u.val) (hz : z ^ n = algebraMap F L u.val) :
    (z / y) ^ n = 1 := by
  rw [div_pow, hy, hz, div_self ((map_ne_zero _).mpr u.ne_zero)]

theorem radical_image {u : Fˣ} {n : ℕ} {y : L}
    (hy : y ^ n = algebraMap F L u.val) (g : Gal(L/F)) :
    g y ^ n = algebraMap F L u.val := by rw [← map_pow, hy, g.commutes]

theorem radical_ne_zero {u : Fˣ} {n : ℕ} {y : L}
    (hy : y ^ (2 ^ n) = algebraMap F L u.val) : y ≠ 0 := by
  intro e
  exact (map_ne_zero (algebraMap F L)).mpr u.ne_zero (by rw [← hy, e, zero_pow (by positivity)])

theorem inertia_power {P : Ideal (𝓞 L)} (prime : P.IsPrime) (odd : (2 : 𝓞 L) ∉ P)
    {τ : Gal(L/F)} (ht : τ ∈ P.inertia Gal(L/F)) {u : Fˣ} {n : ℕ} {y : L}
    (hy : y ^ (2 ^ n) = algebraMap F L u.val) (k : ℕ) :
    (τ ^ k) y = (τ y / y) ^ k * y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := inertia_root prime odd ht (radical_quotient hy (radical_image hy τ))
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, e, pow_succ,
      mul_assoc, div_mul_cancel₀ _ (radical_ne_zero hy)]

theorem frobenius_on_radicals : Statements.FrobeniusOnRadicals := by
  intro F L _ _ _ _ _ p P odd prime lies φ q act τ ht u n y hy
  rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
  have h := radical_quotient hy (radical_image hy τ)
  have he := frobenius_root prime odd φ q act h
  have fix := inertia_root prime odd ht (radical_quotient hy (radical_image hy φ))
  have eq : τ (φ y) / φ y = τ y / y := by
    rw [map_div₀] at fix
    rw [div_eq_div_iff ((map_ne_zero _).mpr (radical_ne_zero hy)) (radical_ne_zero hy)]
    rw [div_eq_div_iff ((map_ne_zero _).mpr (radical_ne_zero hy)) (radical_ne_zero hy)] at fix
    rwa [mul_comm (τ y)]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, inertia_power prime odd ht (radical_image hy φ),
    eq, ← he, map_div₀, div_mul_cancel₀ _ ((map_ne_zero _).mpr (radical_ne_zero hy))]

end B0198.RamifiedCharacters
