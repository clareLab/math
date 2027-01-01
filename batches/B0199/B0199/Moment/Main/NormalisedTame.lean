module

public import B0198.RamifiedCharacters.Arithmetic.InertiaDivisibility
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.Arithmetic.Valuations
public import B0199.Moment.Defs

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField WithZero
  IsDedekindDomain.HeightOneSpectrum

variable (p : ℕ) [Fact p.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L]

theorem root_eq_of_sub_mem (P : Ideal (𝓞 L)) [P.IsPrime] (hp : (p : 𝓞 L) ∉ P)
    (a b : 𝓞 L) (ha : a ^ p = 1) (hb : b ^ p = 1) (h : b - a ∈ P) : b = a := by
  by_contra hab
  have hS : (∑ i ∈ Finset.range p, b ^ i * a ^ (p - 1 - i)) = 0 := by
    have e := Commute.geom_sum₂_mul (Commute.all b a) p
    rw [ha, hb, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hab)
  have hmk : Ideal.Quotient.mk P b = Ideal.Quotient.mk P a := Ideal.Quotient.eq.mpr h
  have e := congrArg (Ideal.Quotient.mk P) hS
  rw [map_sum, map_zero] at e
  simp only [map_mul, map_pow, hmk, ← pow_add] at e
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [show i + (p - 1 - i) = p - 1 by simp at hi; omega])] at e
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e
  have ha0 : Ideal.Quotient.mk P a ^ (p - 1) ≠ 0 := by
    intro h0
    have h1 : Ideal.Quotient.mk P a ^ p = 1 := by rw [← map_pow, ha, map_one]
    rw [← Nat.sub_add_cancel (Fact.out : p.Prime).one_le, pow_succ, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hp0 : ((p : ℕ) : 𝓞 L ⧸ P) = 0 := (mul_eq_zero.mp e).resolve_right ha0
  apply hp
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact hp0

set_option linter.unusedSectionVars false in
theorem p_notMem_primeAbove (q : PrimeIdeal K) (hq : (p : 𝓞 K) ∉ q.asIdeal) :
    (p : 𝓞 L) ∉ primeAbove L q := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  have := over.2
  intro h
  apply hq
  rw [Ideal.mem_of_liesOver (primeAbove L q) q.asIdeal, map_natCast]
  exact h

theorem inertia_fixes_root (q : PrimeIdeal K) (hq : (p : 𝓞 K) ∉ q.asIdeal)
    (τ : Gal(L/K)) (hτ : τ ∈ (primeAbove L q).inertia Gal(L/K))
    (ω : L) (hω : ω ^ p = 1) : τ ω = ω := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  have := over.1
  have hpos := (Fact.out : p.Prime).pos
  have inta : IsIntegral ℤ ω := IsIntegral.of_pow hpos (by rw [hω]; exact isIntegral_one)
  have hτω : (τ ω) ^ p = 1 := by rw [← map_pow, hω, map_one]
  have intb : IsIntegral ℤ (τ ω) := IsIntegral.of_pow hpos (by rw [hτω]; exact isIntegral_one)
  let a : 𝓞 L := ⟨ω, inta⟩
  let b : 𝓞 L := ⟨τ ω, intb⟩
  have hba : τ • a = b := RingOfIntegers.ext rfl
  have hmem : b - a ∈ primeAbove L q := by
    rw [← hba]
    exact Ideal.mem_inertia.mp hτ a
  have e := root_eq_of_sub_mem p (primeAbove L q) (p_notMem_primeAbove p q hq) a b
    (RingOfIntegers.ext (by exact hω)) (RingOfIntegers.ext (by exact hτω)) hmem
  exact congrArg (fun z : 𝓞 L => (z : L)) e

theorem inertia_fixes_unit_root (q : PrimeIdeal K) (hq : (p : 𝓞 K) ∉ q.asIdeal)
    (τ : Gal(L/K)) (hτ : τ ∈ (primeAbove L q).inertia Gal(L/K))
    (u : Kˣ) (hu : ord q u = 0) (w : L) (hw : w ^ p = algebraMap K L u.val) :
    τ w = w := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  have := over.1
  have := over.2
  have hpos := (Fact.out : p.Prime).pos
  have hv : q.valuation K u.val = 1 := by rw [ord_valuation, hu, neg_zero, exp_zero]
  obtain ⟨n, d, hnd⟩ := q.exists_primeCompl_mul_eq_of_integer _ hv.le
  have hn : n ∉ q.asIdeal := by
    rw [← valuation_eq_one_iff_notMem (K := K), ← hnd, map_mul, hv, one_mul,
      (valuation_eq_one_iff_notMem (K := K) q).mpr d.property]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_pow hpos.ne', eq_comm, map_eq_zero_iff _ (algebraMap K L).injective] at hw
    exact u.ne_zero hw
  set dL := algebraMap K L (algebraMap (𝓞 K) K d.val)
  have hd0 : dL ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap K L).injective]
    intro h
    apply d.property
    rw [(map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mp h]
    exact q.asIdeal.zero_mem
  set c := w * dL
  have hc : c ^ p = algebraMap K L (algebraMap (𝓞 K) K (n * d.val ^ (p - 1))) := by
    rw [mul_pow, hw, map_mul, map_pow, map_mul, map_pow, ← hnd, map_mul]
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have intc : IsIntegral ℤ c := IsIntegral.of_pow hpos (by
    rw [hc]
    exact (RingOfIntegers.isIntegral_coe _).algebraMap)
  let cO : 𝓞 L := ⟨c, intc⟩
  have hcO : cO ^ p = algebraMap (𝓞 K) (𝓞 L) (n * d.val ^ (p - 1)) :=
    RingOfIntegers.ext hc
  have hcP : cO ∉ primeAbove L q := by
    intro h
    have h' : algebraMap (𝓞 K) (𝓞 L) (n * d.val ^ (p - 1)) ∈ primeAbove L q := by
      rw [← hcO, ← Nat.sub_add_cancel hpos, pow_succ]
      exact Ideal.mul_mem_left _ _ h
    rw [← Ideal.mem_of_liesOver (primeAbove L q) q.asIdeal] at h'
    rcases Ideal.IsPrime.mem_or_mem inferInstance h' with h1 | h1
    · exact hn h1
    · exact d.property (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h1)
  have hτc : τ c ^ p = c ^ p := by
    rw [← map_pow, hc, AlgEquiv.commutes]
  set ρ := τ c / c
  have hc0 : c ≠ 0 := mul_ne_zero hw0 hd0
  have hρ : ρ ^ p = 1 := by rw [div_pow, hτc, div_self (pow_ne_zero _ hc0)]
  have intρ : IsIntegral ℤ ρ := IsIntegral.of_pow hpos (by rw [hρ]; exact isIntegral_one)
  let ρO : 𝓞 L := ⟨ρ, intρ⟩
  have hτcO : τ • cO = ρO * cO := RingOfIntegers.ext (by
    change τ c = ρ * c
    rw [div_mul_cancel₀ _ hc0])
  have hmem : (ρO - 1) * cO ∈ primeAbove L q := by
    rw [sub_mul, one_mul, ← hτcO]
    exact Ideal.mem_inertia.mp hτ cO
  have hρP : ρO - 1 ∈ primeAbove L q :=
    (Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_right hcP
  have hρ1 : ρO = 1 := root_eq_of_sub_mem p (primeAbove L q) (p_notMem_primeAbove p q hq) 1 ρO
    (one_pow _) (RingOfIntegers.ext (by exact hρ)) hρP
  have hρ1' : ρ = 1 := congrArg (fun z : 𝓞 L => (z : L)) hρ1
  have hτc' : τ c = c := by
    rw [← div_eq_one_iff_eq hc0]
    exact hρ1'
  have hτd : τ dL = dL := AlgEquiv.commutes τ _
  rw [map_mul, hτd] at hτc'
  exact mul_right_cancel₀ hd0 hτc'

set_option linter.deprecated false in
theorem exists_normalisedTame (ζ : Lˣ) (hζu : IsPrimitiveRoot ζ p) (q : PrimeIdeal K)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) : ∃ τ, IsNormalisedTame p K L ζ q τ := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have hprime : p.Prime := Fact.out
  obtain ⟨π, hπ⟩ := q.valuation_exists_uniformizer K
  have nπ : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact exp_ne_zero hπ.symm
  let b := Units.mk0 π nπ
  have hb : ord q b = 1 := by
    have e := ord_valuation q b
    change q.valuation K π = _ at e
    rwa [hπ, exp_inj, neg_inj, eq_comm] at e
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L b.val) hprime.pos
  have hy0 : y₀ ≠ 0 := by
    intro h
    rw [h, zero_pow hprime.ne_zero, eq_comm,
      map_eq_zero_iff _ (algebraMap K L).injective] at hy₀
    exact b.ne_zero hy₀
  obtain ⟨τ₁, hτ₁, hmove⟩ : ∃ τ ∈ (primeAbove L q).inertia Gal(L/K), τ y₀ ≠ y₀ := by
    by_contra hn
    push Not at hn
    have hd := B0198.RamifiedCharacters.inertia_divisibility K L q (primeAbove L q)
      over.1 over.2 p hprime.pos b y₀ hy₀ hn
    rw [hb] at hd
    have h1 := Int.eq_one_of_dvd_one (by positivity) hd
    exact hprime.one_lt.ne' (by exact_mod_cast h1)
  have hζ : IsPrimitiveRoot (ζ : L) p :=
    IsPrimitiveRoot.coe_units_iff.mpr hζu
  set ξ := τ₁ y₀ / y₀
  have hξ : ξ ^ p = 1 := by
    rw [div_pow, ← map_pow, hy₀, AlgEquiv.commutes, div_self]
    rw [← hy₀]
    exact pow_ne_zero _ hy0
  obtain ⟨j, hjp, hjξ⟩ := hζ.eq_pow_of_pow_eq_one hξ
  have hj0 : j ≠ 0 := by
    rintro rfl
    apply hmove
    rw [pow_zero, eq_comm, div_eq_one_iff_eq hy0] at hjξ
    exact hjξ
  set jj : ZMod p := (j : ZMod p)
  have hjj : jj ≠ 0 := by
    intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjp, ZMod.val_zero] at e
    exact hj0 e
  set j' := jj⁻¹.val
  have hjj' : (j * j') % p = 1 := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hjj,
      ZMod.val_one]
  have hζp : (ζ : L) ^ p = 1 := hζ.pow_eq_one
  have hfixζ : τ₁ (ζ : L) = ζ := inertia_fixes_root p q hq τ₁ hτ₁ _ hζp
  have hτ₁y : τ₁ y₀ = (ζ : L) ^ j * y₀ := by
    rw [hjξ, div_mul_cancel₀ _ hy0]
  have hpow : ∀ m : ℕ, (τ₁ ^ m) y₀ = (ζ : L) ^ (j * m) * y₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hfixζ, hτ₁y, Nat.mul_succ,
        pow_add]
      ring
  have hmod : ∀ n : ℕ, (ζ : L) ^ n = (ζ : L) ^ (n % p) := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hζp, one_pow, mul_one]
  have hτy₀ : (τ₁ ^ j') y₀ = (ζ : L) * y₀ := by
    rw [hpow, hmod, hjj', pow_one]
  refine ⟨τ₁ ^ j', pow_mem hτ₁ j', fun x y hx hy => ?_⟩
  let u : Kˣ := x * b⁻¹
  have hu : ord q u = 0 := by
    have e : ord q u = ord q x - ord q b := by
      simp only [u, ord, map_mul, map_inv, toAdd_mul, toAdd_inv]
      ring
    rw [e, hx, hb, sub_self]
  set w := y / y₀
  have hw : w ^ p = algebraMap K L u.val := by
    simp only [w, u, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀]
    rw [div_pow, hy, hy₀, div_eq_mul_inv]
  have hτw := inertia_fixes_unit_root p q hq _ (pow_mem hτ₁ j') u hu w hw
  have hy' : y = w * y₀ := by rw [div_mul_cancel₀ _ hy0]
  rw [hy', map_mul, hτw, hτy₀]
  ring

end B0199.Moment
