module

public import B0199.Moment.Local.Conditions
public import B0198.Arithmetic.Valuations
public import B0198.RamifiedCharacters.Arithmetic.InertiaDivisibility
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.IsAlgClosed.Basic

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField WithZero IsDedekindDomain.HeightOneSpectrum

section Roots

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

theorem valuation_scaling (q : PrimeIdeal K) {n : ℕ} (hn : 0 < n) (a : Kˣ)
    (ha : (n : ℤ) ∣ ord q a) :
    ∃ b : K, b ≠ 0 ∧ ∃ x : 𝓞 K, x ∉ q.asIdeal ∧ a.val * b ^ n = algebraMap (𝓞 K) K x := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨u, hu⟩ := q.valuation_surjective K (exp m)
  have he : q.valuation K (a.val * u ^ n) = 1 := by
    rw [map_mul, map_pow, hu, ord_valuation, hm, ← exp_nsmul, ← exp_add, exp_eq_one,
      Int.nsmul_eq_mul]
    ring
  obtain ⟨x, d, hd⟩ := q.exists_primeCompl_mul_eq_of_integer _ he.le
  have hd1 : q.valuation K (algebraMap (𝓞 K) K d.val) = 1 :=
    (valuation_eq_one_iff_notMem (K := K) q).mpr d.property
  have hx1 : q.valuation K (algebraMap (𝓞 K) K x) = 1 := by
    rw [← hd, map_mul, he, hd1, one_mul]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set D := algebraMap (𝓞 K) K d.val
  have hb : a.val * (u * D) ^ (k + 1) = algebraMap (𝓞 K) K (x * d.val ^ k) := by
    have e : a.val * (u * D) ^ (k + 1) = a.val * u ^ (k + 1) * D * D ^ k := by ring
    rw [e, hd, map_mul, map_pow]
  have hv : q.valuation K (algebraMap (𝓞 K) K (x * d.val ^ k)) = 1 := by
    rw [map_mul, map_pow, map_mul, map_pow, hx1, hd1, one_pow, one_mul]
  refine ⟨u * D, ?_, x * d.val ^ k, (valuation_eq_one_iff_notMem (K := K) q).mp hv, hb⟩
  intro h
  rw [← hb, h, zero_pow (by omega), mul_zero, map_zero] at hv
  exact zero_ne_one hv

theorem unramified_root (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) (prime : P.IsPrime) (lies : P.LiesOver q.asIdeal)
    (a : Kˣ) (ha : (p : ℤ) ∣ ord q a) (z : L) (hz : z ^ p = algebraMap K L a.val)
    (g : Gal(L/K)) (hg : g ∈ P.inertia Gal(L/K)) : g z = z := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, nb, x, nx, h⟩ := valuation_scaling q hp.pos a ha
  set w := z * algebraMap K L b with hwdef
  have hw : w ^ p = algebraMap K L (algebraMap (𝓞 K) K x) := by
    rw [← h, map_mul, map_pow, ← hz, mul_pow]
  have int : IsIntegral ℤ w := by
    apply IsIntegral.of_pow hp.pos
    rw [hw]
    exact (RingOfIntegers.isIntegral_coe x).algebraMap
  let y : 𝓞 L := ⟨w, int⟩
  have hy : y ^ p = algebraMap (𝓞 K) (𝓞 L) x := RingOfIntegers.ext hw
  have ny : y ∉ P := by
    intro hy'
    apply nx
    rw [Ideal.mem_of_liesOver P q.asIdeal, ← hy]
    exact P.pow_mem_of_mem hy' p hp.pos
  have w0 : w ≠ 0 := by
    intro e
    apply ny
    have : y = 0 := RingOfIntegers.ext e
    rw [this]
    exact P.zero_mem
  have gw : (g w) ^ p = w ^ p := by
    rw [← map_pow, hw, g.commutes]
  have fixed : g w = w := by
    by_contra ne
    set ξ := g w / w with hξ
    have ξp : ξ ^ p = 1 := by
      rw [hξ, div_pow, gw, div_self (pow_ne_zero p w0)]
    have ξ1 : ξ ≠ 1 := by
      intro e
      exact ne ((div_eq_one_iff_eq w0).mp e)
    have ξint : IsIntegral ℤ ξ := by
      apply IsIntegral.of_pow hp.pos
      rw [ξp]
      exact isIntegral_one
    let η : 𝓞 L := ⟨ξ, ξint⟩
    have ηp : η ^ p = 1 := RingOfIntegers.ext ξp
    have η1 : η ≠ 1 := fun e => ξ1 (by have h := congrArg (fun t : 𝓞 L => (t : L)) e; exact h)
    have prim : IsPrimitiveRoot η p := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime ηp η1)
    have hgy : g • y - y = (η - 1) * y := by
      apply RingOfIntegers.ext
      change g w - w = (ξ - 1) * w
      rw [hξ]
      field_simp
    have hmem : (η - 1) * y ∈ P := by
      rw [← hgy]
      exact (Ideal.mem_inertia.mp hg) y
    have hη : η - 1 ∈ P := (prime.mem_or_mem hmem).resolve_right ny
    have hη1 : Ideal.Quotient.mk P η = 1 := by
      rw [← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq]
      exact hη
    have hsum := congrArg (Ideal.Quotient.mk P) (prim.geom_sum_eq_zero hp.one_lt)
    rw [map_sum, map_zero] at hsum
    simp only [map_pow, hη1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hsum
    have hpP : (p : 𝓞 L) ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact hsum
    apply hq
    rw [Ideal.mem_of_liesOver P q.asIdeal, map_natCast]
    exact hpP
  rw [hwdef, map_mul, g.commutes] at fixed
  exact mul_right_cancel₀ ((map_ne_zero (algebraMap K L)).mpr nb) fixed

theorem inertia_fixes_root_of_unity (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ}
    (hp : p.Prime) (hq : (p : 𝓞 K) ∉ q.asIdeal) (prime : P.IsPrime)
    (lies : P.LiesOver q.asIdeal) (ξ : L) (hξ : ξ ^ p = 1) (g : Gal(L/K))
    (hg : g ∈ P.inertia Gal(L/K)) : g ξ = ξ :=
  unramified_root q P hp hq prime lies 1 (by simp [ord]) ξ (by simpa using hξ) g hg

end Roots

theorem tameGeneratorsExist : TameGeneratorsExist := by
  intro p _ K L _ _ _ _ _ ζ hζ q hq
  have hp : p.Prime := Fact.out
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  set P := primeAbove L q
  have hζL : IsPrimitiveRoot (ζ : L) p := IsPrimitiveRoot.coe_units_iff.mpr hζ
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius K L q P over.1 over.2
  have hφm : φ ∈ decomposition L (.inl q) :=
    B0198.RamifiedCharacters.frobenius_mem_stabilizer q P over.1 over.2 φ hφ
  obtain ⟨u, hu⟩ := q.valuation_exists_uniformizer K
  have nu : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact exp_ne_zero hu.symm
  let π := Units.mk0 u nu
  have hπ : ord q π = 1 := by
    have e := ord_valuation q π
    change q.valuation K u = _ at e
    rwa [hu, exp_inj, neg_inj, eq_comm] at e
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L π.val) hp.pos
  have y0 : y ≠ 0 := by
    intro e
    rw [e, zero_pow hp.ne_zero] at hy
    exact (map_ne_zero (algebraMap K L)).mpr π.ne_zero hy.symm
  have moved : ∃ g ∈ P.inertia Gal(L/K), g y ≠ y := by
    by_contra hn
    push Not at hn
    have hd := B0198.RamifiedCharacters.inertia_divisibility K L q P over.1 over.2 p hp.pos
      π y hy hn
    rw [hπ] at hd
    have h1 : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos hd
    have h2 := hp.two_le
    omega
  obtain ⟨g, hg, hgy⟩ := moved
  have fixμ : ∀ ξ : L, ξ ^ p = 1 → g ξ = ξ := fun ξ hξ =>
    inertia_fixes_root_of_unity q P hp hq over.1 over.2 ξ hξ g hg
  have gyp : (g y / y) ^ p = 1 := by
    rw [div_pow, ← map_pow, hy, g.commutes, div_self ((map_ne_zero _).mpr π.ne_zero)]
  obtain ⟨j, hjp, hj⟩ := hζL.eq_pow_of_pow_eq_one gyp
  have gy : g y = (ζ : L) ^ j * y := by
    rw [hj, div_mul_cancel₀ _ y0]
  have hj0 : j ≠ 0 := by
    rintro rfl
    apply hgy
    rw [gy, pow_zero, one_mul]
  have hcop : p.Coprime j :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) hjp)
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  set k := ((j : ZMod p)⁻¹).val
  have hjk : ((j * k : ℕ) : ZMod p) = 1 := by
    have hj' : (j : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) hjp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hj']
  have hmod : (j * k) % p = 1 := by
    rw [← ZMod.val_natCast, hjk, ZMod.val_one]
  have ζjk : (ζ : L) ^ (j * k) = ζ := by
    rw [← Nat.div_add_mod (j * k) p, hmod, pow_add, pow_mul, hζL.pow_eq_one, one_pow, one_mul,
      pow_one]
  have fixj : ∀ n : ℕ, (g ^ n) ((ζ : L) ^ j) = (ζ : L) ^ j := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, fixμ _ (by rw [← pow_mul, mul_comm, pow_mul,
        hζL.pow_eq_one, one_pow]), ih]
  have powy : ∀ n : ℕ, (g ^ n) y = ((ζ : L) ^ j) ^ n * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, gy, map_mul, fixj, ih, pow_succ]; ring
  have hτI : g ^ k ∈ P.inertia Gal(L/K) := Subgroup.pow_mem _ hg k
  have τy : (g ^ k) y = (ζ : L) * y := by
    rw [powy, ← pow_mul, ζjk]
  refine ⟨g ^ k, φ, ⟨hτI, fun x y' hx hy' => ?_⟩, hφm, hφ⟩
  set w := y' / y with hw
  have hwp : w ^ p = algebraMap K L (x * π⁻¹).val := by
    rw [hw, div_pow, hy', hy, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
      div_eq_mul_inv]
  have hord : ord q (x * π⁻¹) = 0 := by
    have e : ord q (x * π⁻¹) = ord q x - ord q π := by
      simp only [ord, map_mul, map_inv, toAdd_mul, toAdd_inv]
      ring
    rw [e, hx, hπ, sub_self]
  have τw : (g ^ k) w = w :=
    unramified_root q P hp hq over.1 over.2 (x * π⁻¹) (by rw [hord]; exact dvd_zero _) w hwp
      (g ^ k) hτI
  have e : y' = w * y := by rw [hw, div_mul_cancel₀ _ y0]
  rw [e, map_mul, τw, τy]
  ring

end B0199.Moment.Local
