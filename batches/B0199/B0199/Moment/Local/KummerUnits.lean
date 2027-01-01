module

public import B0199.Moment.Local.LocalInvariant
public import B0199.Moment.Local.SectionCochains
public import B0198.RamifiedCharacters.Core.InfiniteDecomposition
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCoboundary
import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [Field L] [Algebra K L]

def RootsFixed (p : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ (g : Gal(L/K)) (ξ : L), ξ ^ p = 1 → g ξ = ξ

theorem rootsFixed_of_primitive {ζ : K} (hζ : IsPrimitiveRoot ζ p) : RootsFixed p K L := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro g ξ hξ
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) p :=
    hζ.map_of_injective (algebraMap K L).injective
  obtain ⟨i, -, rfl⟩ := hζL.eq_pow_of_pow_eq_one hξ
  rw [map_pow, g.commutes]

theorem exists_root [IsAlgClosure K L] (π : K) : ∃ r : L, r ^ p = algebraMap K L π := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  exact IsAlgClosed.exists_pow_nat_eq _ (Fact.out : p.Prime).pos

section Kummer

variable [IsAlgClosure K L] (hμ : RootsFixed p K L)
include hμ

omit [IsAlgClosure K L] in
theorem kummerCocycle_spec {π : K} (hπ : π ≠ 0) (g : Gal(L/K)) {r : L}
    (hr : r ^ p = algebraMap K L π) :
    g r = ((Additive.toMul (kummerCocycle p K L π g) : rootsOfUnity p L) : Lˣ) * r := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hπL : algebraMap K L π ≠ 0 := (map_ne_zero _).mpr hπ
  have hr0 : r ≠ 0 := fun h => hπL (by rw [← hr, h, zero_pow hp.ne_zero])
  have hex : ∃ a : Additive (rootsOfUnity p L), ∃ r' : L, r' ^ p = algebraMap K L π ∧
      r' ≠ 0 ∧ g r' = ((Additive.toMul a : rootsOfUnity p L) : Lˣ) * r' := by
    have h1 : (g r / r) ^ p = 1 := by
      rw [div_pow, ← map_pow, hr, g.commutes, div_self hπL]
    refine ⟨Additive.ofMul (rootsOfUnity.mkOfPowEq (g r / r) h1), r, hr, hr0, ?_⟩
    rw [toMul_ofMul, rootsOfUnity.coe_mkOfPowEq, div_mul_cancel₀ _ hr0]
  obtain ⟨r', hr', hr'0, e⟩ := Classical.epsilon_spec hex
  set a := kummerCocycle p K L π g
  change g r' = ((Additive.toMul a : rootsOfUnity p L) : Lˣ) * r' at e
  have hε : (r / r') ^ p = 1 := by rw [div_pow, hr, hr', div_self hπL]
  have hfix : g (r / r') = r / r' := hμ g _ hε
  have er : r = r / r' * r' := by rw [div_mul_cancel₀ _ hr'0]
  conv_lhs => rw [er]
  rw [map_mul, hfix, e]
  conv_rhs => rw [er]
  ring

omit [IsAlgClosure K L] in
theorem kummerCocycle_eq {π : K} (hπ : π ≠ 0) (g : Gal(L/K)) {r : L}
    (hr : r ^ p = algebraMap K L π) {a : Additive (rootsOfUnity p L)}
    (h : g r = ((Additive.toMul a : rootsOfUnity p L) : Lˣ) * r) : kummerCocycle p K L π g = a := by
  have hp : p.Prime := Fact.out
  have hπL : algebraMap K L π ≠ 0 := (map_ne_zero _).mpr hπ
  have hr0 : r ≠ 0 := fun h => hπL (by rw [← hr, h, zero_pow hp.ne_zero])
  have e := (kummerCocycle_spec hμ hπ g hr).symm.trans h
  exact Additive.toMul.injective (Subtype.ext (Units.ext (mul_right_cancel₀ hr0 e)))

omit [IsAlgClosure K L] in
theorem kummerCocycle_eq_zero_iff {π : K} (hπ : π ≠ 0) (g : Gal(L/K)) {r : L}
    (hr : r ^ p = algebraMap K L π) : kummerCocycle p K L π g = 0 ↔ g r = r := by
  constructor
  · intro h
    rw [kummerCocycle_spec hμ hπ g hr, h]
    simp
  · intro h
    apply kummerCocycle_eq hμ hπ g hr
    rw [h]
    simp

theorem kummerCocycle_mul_left {π π' : K} (hπ : π ≠ 0) (hπ' : π' ≠ 0) (g : Gal(L/K)) :
    kummerCocycle p K L (π * π') g = kummerCocycle p K L π g + kummerCocycle p K L π' g := by
  obtain ⟨r, hr⟩ := exists_root (p := p) (L := L) π
  obtain ⟨r', hr'⟩ := exists_root (p := p) (L := L) π'
  apply kummerCocycle_eq hμ (mul_ne_zero hπ hπ') g (r := r * r')
    (by rw [mul_pow, hr, hr', map_mul])
  rw [map_mul, kummerCocycle_spec hμ hπ g hr, kummerCocycle_spec hμ hπ' g hr', toMul_add]
  push_cast
  ring

theorem kummerCocycle_mul_right {π : K} (hπ : π ≠ 0) (g h : Gal(L/K)) :
    kummerCocycle p K L π (g * h) = kummerCocycle p K L π g + kummerCocycle p K L π h := by
  obtain ⟨r, hr⟩ := exists_root (p := p) (L := L) π
  apply kummerCocycle_eq hμ hπ (g * h) hr
  have hfix : g (((Additive.toMul (kummerCocycle p K L π h) : rootsOfUnity p L) : Lˣ) : L) =
      ((Additive.toMul (kummerCocycle p K L π h) : rootsOfUnity p L) : Lˣ) := by
    apply hμ
    rw [← Units.val_pow_eq_pow_val, (Additive.toMul (kummerCocycle p K L π h)).2, Units.val_one]
  rw [AlgEquiv.mul_apply, kummerCocycle_spec hμ hπ h hr, map_mul, hfix,
    kummerCocycle_spec hμ hπ g hr, toMul_add]
  push_cast
  ring

omit [IsAlgClosure K L] in
theorem kummerCocycle_pow {y : K} (hy : y ≠ 0) (g : Gal(L/K)) :
    kummerCocycle p K L (y ^ p) g = 0 :=
  (kummerCocycle_eq_zero_iff hμ (pow_ne_zero p hy) g (r := algebraMap K L y)
    (by rw [map_pow])).mpr (g.commutes y)

theorem kummerCocycle_locallyConstant {π : K} (hπ : π ≠ 0) :
    IsLocallyConstant (kummerCocycle p K L π) := by
  obtain ⟨r, hr⟩ := exists_root (p := p) (L := L) π
  apply locallyConstant_of_factor (apply_locallyConstant (K := K) r)
  intro g g' e
  apply kummerCocycle_eq hμ hπ g hr
  rw [e, kummerCocycle_spec hμ hπ g' hr]

theorem kummerCocycle_conj {π : K} (hπ : π ≠ 0) (h g : Gal(L/K)) :
    kummerCocycle p K L π (h * g * h⁻¹) = kummerCocycle p K L π g := by
  rw [kummerCocycle_mul_right hμ hπ, kummerCocycle_mul_right hμ hπ, add_comm,
    ← add_assoc, ← kummerCocycle_mul_right hμ hπ, inv_mul_cancel]
  have e := kummerCocycle_mul_right hμ hπ (1 : Gal(L/K)) 1
  rw [mul_one] at e
  rw [left_eq_add.mp e, zero_add]

theorem kummerCocycle_unramified [NumberField K] {r : PrimeIdeal K} (hr : (p : 𝓞 K) ∉ r.asIdeal)
    {y : Kˣ}
    (hy : ord r y = 0) (Q : Ideal (𝓞 L)) (pr : Q.IsPrime) (lies : Q.LiesOver r.asIdeal)
    {g : Gal(L/K)} (hg : g ∈ Q.inertia Gal(L/K)) : kummerCocycle p K L y.val g = 0 := by
  obtain ⟨z, hz⟩ := exists_root (p := p) (L := L) y.val
  exact (kummerCocycle_eq_zero_iff hμ y.ne_zero g hz).mpr
    (unramified_radical r Q pr lies hr y (by rw [hy]; exact dvd_zero _) z hz g hg)

end Kummer

section Norms

theorem absNorm_modEq_one [NumberField K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (r : PrimeIdeal K)
    (hr : (p : 𝓞 K) ∉ r.asIdeal) : Ideal.absNorm r.asIdeal ≡ 1 [MOD p] := by
  classical
  have hp : p.Prime := Fact.out
  have hint : IsIntegral ℤ ζ := root_of_unity_integral hp.pos hζ.pow_eq_one
  let z : 𝓞 K := ⟨ζ, hint⟩
  have hz : z ^ p = 1 := RingOfIntegers.ext hζ.pow_eq_one
  have : Finite (𝓞 K ⧸ r.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient r.ne_bot
  have : Fintype (𝓞 K ⧸ r.asIdeal) := Fintype.ofFinite _
  have : r.asIdeal.IsMaximal := r.isMaximal
  let k := 𝓞 K ⧸ r.asIdeal
  let _ : Field k := Ideal.Quotient.field r.asIdeal
  let zk : k := Ideal.Quotient.mk r.asIdeal z
  have hzk : zk ^ p = 1 := by rw [← map_pow, hz, map_one]
  have hne : zk ≠ 1 := by
    intro h1
    have hzp : IsPrimitiveRoot z p :=
      IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
        (IsFractionRing.injective (𝓞 K) K)
    have hsum := congrArg (Ideal.Quotient.mk r.asIdeal) (hzp.geom_sum_eq_zero hp.one_lt)
    rw [map_sum, map_zero] at hsum
    simp only [map_pow] at hsum
    change ∑ i ∈ Finset.range p, zk ^ i = 0 at hsum
    rw [h1] at hsum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    apply hr
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact hsum
  have hu : IsUnit zk := IsUnit.of_pow_eq_one hzk hp.ne_zero
  have hord : orderOf hu.unit = p := by
    apply orderOf_eq_prime
    · exact Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hzk, Units.val_one])
    · intro h
      exact hne (by rw [← hu.unit_spec, h, Units.val_one])
  have hdvd : p ∣ Fintype.card kˣ := hord ▸ orderOf_dvd_card
  rw [Fintype.card_units] at hdvd
  have hN : Ideal.absNorm r.asIdeal = Fintype.card k := by
    rw [← card_eq_absNorm, Nat.card_eq_fintype_card]
  have h1 : 1 ≤ Fintype.card k := Fintype.card_pos
  rw [hN]
  exact (Nat.modEq_iff_dvd' h1).mpr hdvd |>.symm

end Norms

end B0199.Moment.Local
