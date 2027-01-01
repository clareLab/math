module

public import B0199.Moment.Arith.InertiaCharacters
public import B0199.Moment.Arith.UnramifiedCharacters
public import B0199.Moment.Arith.EnlargedSet
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteFrobenius
public import B0198.Arithmetic.Valuations

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField WithZero

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

omit [Fact p.Prime] in
theorem exists_ord_eq_one (q : PrimeIdeal F) : ∃ x : Fˣ, ord q x = 1 := by
  obtain ⟨v, hv⟩ := q.valuation_exists_uniformizer F
  have nv : v ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact exp_ne_zero hv.symm
  refine ⟨Units.mk0 v nv, ?_⟩
  have e := ord_valuation q (Units.mk0 v nv)
  change q.valuation F v = _ at e
  rwa [hv, exp_inj, neg_inj, eq_comm] at e

omit [NumberField F] in
theorem exists_root_ratio (ζ : L) (hζ : IsPrimitiveRoot ζ p) (σ : Gal(L/F)) (x : F) (y : L)
    (hy : y ^ p = algebraMap F L x) (hy0 : y ≠ 0) : ∃ k : ℕ, k < p ∧ σ y = ζ ^ k * y := by
  have hξ : (σ y / y) ^ p = 1 := by
    rw [div_pow, ← map_pow, hy, AlgEquiv.commutes, ← hy, div_self (pow_ne_zero _ hy0)]
  obtain ⟨k, hk, hk'⟩ := hζ.eq_pow_of_pow_eq_one hξ
  exact ⟨k, hk, by rw [hk', div_mul_cancel₀ _ hy0]⟩

variable [IsAlgClosure F L]

theorem character_eq_value_mul (χ : PChar p F L) (q : PrimeIdeal F) (hq : (p : 𝓞 F) ∉ q.asIdeal)
    (ζ : L) (hζ : IsPrimitiveRoot ζ p) (x : Fˣ) (hx : ord q x = 1) (y : L)
    (hy : y ^ p = algebraMap F L x.val) (τ : Gal(L/F))
    (hτ : τ ∈ (primeAbove L q).inertia Gal(L/F)) (hτy : τ y = ζ * y) :
    ∀ σ ∈ (primeAbove L q).inertia Gal(L/F), ∀ k : ℕ, σ y = ζ ^ k * y →
      Multiplicative.toAdd (χ.1 σ) = Multiplicative.toAdd (χ.1 τ) * k := by
  obtain ⟨a, ha⟩ := inertia_character_multiple χ q hq ζ hζ x hx y hy
  have h1 := ha τ hτ 1 (by rw [pow_one]; exact hτy)
  rw [Nat.cast_one, mul_one] at h1
  intro σ hσ k hk
  rw [h1]
  exact ha σ hσ k hk

theorem not_ramified_of_value_eq_one (χ : PChar p F L) (q : PrimeIdeal F)
    (hq : (p : 𝓞 F) ∉ q.asIdeal) (ζ : L) (hζ : IsPrimitiveRoot ζ p) (x : Fˣ) (hx : ord q x = 1)
    (y : L) (hy : y ^ p = algebraMap F L x.val) (τ : Gal(L/F))
    (hτ : τ ∈ (primeAbove L q).inertia Gal(L/F)) (hτy : τ y = ζ * y) (h1 : χ.1 τ = 1) :
    ¬ ramifiedAt p L χ q := by
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow (Fact.out : p.Prime).ne_zero, eq_comm,
      map_eq_zero_iff _ (algebraMap F L).injective] at hy
    exact x.ne_zero hy
  rintro ⟨σ, hσ, hne⟩
  obtain ⟨k, -, hk⟩ := exists_root_ratio ζ hζ σ x.val y hy hy0
  have e := character_eq_value_mul χ q hq ζ hζ x hx y hy τ hτ hτy σ hσ k hk
  rw [h1, toAdd_one, zero_mul] at e
  exact hne (by rw [← ofAdd_toAdd (χ.1 σ), e, ofAdd_zero])

theorem exists_tame_element (q : PrimeIdeal F) (hq : (p : 𝓞 F) ∉ q.asIdeal) (ζ : L)
    (hζ : IsPrimitiveRoot ζ p) (x : Fˣ) (hx : ord q x = 1) (y : L)
    (hy : y ^ p = algebraMap F L x.val) :
    ∃ τ ∈ (primeAbove L q).inertia Gal(L/F), τ y = ζ * y := by
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  have hpos := (Fact.out : p.Prime).pos
  have hpP : (p : 𝓞 L) ∉ primeAbove L q := p_notMem_of_liesOver p q hq _
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hpos.ne', eq_comm, map_eq_zero_iff _ (algebraMap F L).injective] at hy
    exact x.ne_zero hy
  have hnot : ¬ ∀ σ ∈ (primeAbove L q).inertia Gal(L/F), σ y = y := by
    intro hfix
    have hd := B0198.RamifiedCharacters.inertia_divisibility F L q _ hP hlies p hpos x y hy hfix
    rw [hx] at hd
    have h1 := Int.eq_one_of_dvd_one (by positivity) hd
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h1)
  push Not at hnot
  obtain ⟨σ, hσ, hne⟩ := hnot
  obtain ⟨k, hk, hσy⟩ := exists_root_ratio ζ hζ σ x.val y hy hy0
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    apply hne
    rw [hσy, (hζ.pow_eq_one_iff_dvd k).mpr h0, one_mul]
  have hσζ : σ ζ = ζ := inertia_fixes_root_of_unity p _ hpP σ hσ ζ hζ.pow_eq_one
  have hpow : ∀ n : ℕ, (σ ^ n) y = ζ ^ (k * n) * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hσζ, hσy, ← mul_assoc, ← pow_add]
      ring_nf
  set m := ((k : ZMod p)⁻¹).val with hm
  have hkm : ((k * m : ℕ) : ZMod p) = 1 := by
    have : Fact p.Prime := inferInstance
    push_cast
    rw [hm, ZMod.natCast_zmod_val, mul_inv_cancel₀ hk0]
  have hmod : (k * m) % p = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' (k * m) 1 p).mp (by rw [hkm, Nat.cast_one])
    rw [h, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
  refine ⟨σ ^ m, Subgroup.pow_mem _ hσ m, ?_⟩
  rw [hpow m, ← Nat.mod_add_div (k * m) p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one,
    hmod, pow_one]

theorem norm_mod_of_ramified (χ : PChar p F L) (q : PrimeIdeal F) (hq : (p : 𝓞 F) ∉ q.asIdeal)
    (hram : ramifiedAt p L χ q) : Ideal.absNorm q.asIdeal ≡ 1 [MOD p] := by
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  set P := primeAbove L q with hPdef
  have hpos := (Fact.out : p.Prime).pos
  have hpP : (p : 𝓞 L) ∉ P := p_notMem_of_liesOver p q hq _
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
  obtain ⟨x, hx⟩ := exists_ord_eq_one q
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L x.val) hpos
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hpos.ne', eq_comm, map_eq_zero_iff _ (algebraMap F L).injective] at hy
    exact x.ne_zero hy
  obtain ⟨a, ha⟩ := inertia_character_multiple χ q hq ζ hζ x hx y hy
  obtain ⟨σ, hσ, hne⟩ := hram
  obtain ⟨k, -, hσy⟩ := exists_root_ratio ζ hζ σ x.val y hy hy0
  have hak : Multiplicative.toAdd (χ.1 σ) = a * k := ha σ hσ k hσy
  have hak0 : a * (k : ZMod p) ≠ 0 := by
    rw [← hak]
    intro h0
    exact hne (by rw [← ofAdd_toAdd (χ.1 σ), h0, ofAdd_zero])
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius F L q P hP hlies
  set N := Nat.card (𝓞 F ⧸ q.asIdeal) with hN
  have hζint : IsIntegral ℤ ζ :=
    IsIntegral.of_pow hpos (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  let z : 𝓞 L := ⟨ζ, hζint⟩
  have hz : z ^ p = 1 := RingOfIntegers.ext (by exact hζ.pow_eq_one)
  have hφz : (φ • z) ^ p = 1 := by rw [← smul_pow', hz, smul_one]
  have hzN : (z ^ N) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have hφζ : φ ζ = ζ ^ N := by
    have e := root_eq_of_sub_mem p P hpP (z ^ N) (φ • z) hzN hφz (hφ z)
    exact congrArg (fun w : 𝓞 L => (w : L)) e
  have hφP : ∀ w ∈ P, φ • w ∈ P := by
    intro w hw
    have h1 := hφ w
    have h2 : w ^ N ∈ P := Ideal.pow_mem_of_mem P hw N (Nat.card_pos (α := 𝓞 F ⧸ q.asIdeal))
    have := P.add_mem h1 h2
    rwa [sub_add_cancel] at this
  have hσ' : φ * σ * φ⁻¹ ∈ P.inertia Gal(L/F) := by
    rw [Ideal.mem_inertia] at hσ ⊢
    intro w
    have h := hφP _ (hσ (φ⁻¹ • w))
    rw [smul_sub, ← mul_smul, smul_inv_smul] at h
    rwa [mul_smul, mul_smul]
  obtain ⟨j, -, hj⟩ := exists_root_ratio ζ hζ φ⁻¹ x.val y hy hy0
  have hσζ : σ ζ = ζ := inertia_fixes_root_of_unity p P hpP σ hσ ζ hζ.pow_eq_one
  have hφy : y = ζ ^ (N * j) * φ y := by
    have e := congrArg φ hj
    rw [show φ (φ⁻¹ y) = y from by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply],
      map_mul, map_pow, hφζ, ← pow_mul] at e
    exact e
  have hσ'y : (φ * σ * φ⁻¹) y = ζ ^ (N * k) * y := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hj, map_mul, map_pow, hσζ, hσy, map_mul, map_mul,
      map_pow, map_pow, hφζ]
    conv_rhs => rw [hφy]
    ring
  have e2 : Multiplicative.toAdd (χ.1 (φ * σ * φ⁻¹)) = a * ((N * k : ℕ) : ZMod p) :=
    ha _ hσ' (N * k) hσ'y
  have e3 : χ.1 (φ * σ * φ⁻¹) = χ.1 σ := by
    rw [map_mul, map_mul, mul_comm (χ.1 φ), mul_assoc, ← map_mul, mul_inv_cancel, map_one,
      mul_one]
  rw [e3, hak] at e2
  have hN1 : (N : ZMod p) = 1 := by
    push_cast at e2
    have h3 : a * (k : ZMod p) * ((N : ZMod p) - 1) = 0 := by linear_combination -e2
    have h4 := (mul_eq_zero.mp h3).resolve_left hak0
    exact sub_eq_zero.mp h4
  rw [hN, B0198.Moment.Arith.card_quotient_eq_absNorm] at hN1
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [hN1, Nat.cast_one])

theorem supportSet_spec (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) (χ : PChar p F L) :
    (supportSet p L S χ).Finite ∧ ∀ q ∈ supportSet p L S χ,
      (p : 𝓞 F) ∉ q.asIdeal ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD p] := by
  refine ⟨(finite_ramified χ).subset fun q hq => hq.2, fun q hq => ?_⟩
  have hp : (p : 𝓞 F) ∉ q.asIdeal := fun h => hq.1 (hS q h)
  exact ⟨hp, norm_mod_of_ramified χ q hp hq.2⟩

end B0199.Moment.Arith
