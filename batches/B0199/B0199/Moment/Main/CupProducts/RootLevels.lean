module

public import B0199.Moment.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section

namespace B0199.Moment.CupProducts

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

section Roots

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

theorem eq_of_sub_mem_prime (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) [P.LiesOver q.asIdeal] {a b : 𝓞 L} (ha : a ^ p = 1)
    (hb : b ^ p = 1) (hab : a - b ∈ P) : a = b := by
  have hbb : b * b ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hb]
  set c := a * b ^ (p - 1) with hc
  have hcp : c ^ p = 1 := by
    rw [hc, mul_pow, ha, ← pow_mul, mul_comm (p - 1) p, pow_mul, hb, one_pow, one_mul]
  have hc1 : c - 1 ∈ P := by
    have e : c - 1 = (a - b) * b ^ (p - 1) := by rw [hc, sub_mul, hbb]
    rw [e]
    exact P.mul_mem_right _ hab
  by_cases e : c = 1
  · calc a = a * (b * b ^ (p - 1)) := by rw [hbb, mul_one]
      _ = c * b := by rw [hc]; ring
      _ = b := by rw [e, one_mul]
  exfalso
  have : Fact p.Prime := ⟨hp⟩
  have prim : IsPrimitiveRoot c p := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hcp e)
  have hm : Ideal.Quotient.mk P c = 1 := by
    rw [← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq]
    exact hc1
  have hsum := congrArg (Ideal.Quotient.mk P) (prim.geom_sum_eq_zero hp.one_lt)
  rw [map_sum, map_zero] at hsum
  simp only [map_pow, hm, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hsum
  have hpP : (p : 𝓞 L) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact hsum
  apply hq
  rw [Ideal.mem_of_liesOver P q.asIdeal, map_natCast]
  exact hpP

theorem isIntegral_of_pow_eq_one {p : ℕ} (hp : 0 < p) {ξ : L} (h : ξ ^ p = 1) :
    IsIntegral ℤ ξ :=
  IsIntegral.of_pow hp (by rw [h]; exact isIntegral_one)

theorem inertia_fixes_root (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) [P.LiesOver q.asIdeal] (g : Gal(L/K))
    (hg : g ∈ P.inertia Gal(L/K)) (ξ : L) (hξ : ξ ^ p = 1) : g ξ = ξ := by
  let a : 𝓞 L := ⟨ξ, isIntegral_of_pow_eq_one hp.pos hξ⟩
  have ha : a ^ p = 1 := RingOfIntegers.ext hξ
  have hga : (g • a) ^ p = 1 := by rw [← smul_pow', ha, smul_one]
  have e := eq_of_sub_mem_prime q P hp hq hga ha (Ideal.mem_inertia.mp hg a)
  exact congrArg (fun t : 𝓞 L => (t : L)) e

theorem frobenius_fixes_root (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) [P.LiesOver q.asIdeal]
    (hN : Nat.card (𝓞 K ⧸ q.asIdeal) ≡ 1 [MOD p]) (φ : Gal(L/K))
    (hφ : IsFrobenius L q P φ) (ξ : L) (hξ : ξ ^ p = 1) : φ ξ = ξ := by
  let a : 𝓞 L := ⟨ξ, isIntegral_of_pow_eq_one hp.pos hξ⟩
  have ha : a ^ p = 1 := RingOfIntegers.ext hξ
  have hpow : a ^ Nat.card (𝓞 K ⧸ q.asIdeal) = a := by
    conv_lhs => rw [← Nat.mod_add_div (Nat.card (𝓞 K ⧸ q.asIdeal)) p]
    rw [pow_add, pow_mul, ha, one_pow, mul_one, hN, Nat.mod_eq_of_lt hp.one_lt, pow_one]
  have hφa : (φ • a) ^ p = 1 := by rw [← smul_pow', ha, smul_one]
  have hmem := hφ a
  rw [hpow] at hmem
  have e := eq_of_sub_mem_prime q P hp hq hφa ha hmem
  exact congrArg (fun t : 𝓞 L => (t : L)) e

omit [NumberField K] in
theorem card_quotient_eq_absNorm [NumberField K] (q : PrimeIdeal K) :
    Nat.card (𝓞 K ⧸ q.asIdeal) = Ideal.absNorm q.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

end Roots

variable (D : Datum)

theorem cyclotomicModP_eq_one (hζ : IsPrimitiveRoot (zetaL D) D.p) (g : Gal(D.L/D.F))
    (hg : g (zetaL D : D.L) = zetaL D) : cyclotomicModP D g = 1 := by
  have hp : D.p.Prime := Fact.out
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : NeZero (D.p : D.L) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have hζ' : IsPrimitiveRoot (zetaL D : D.L) D.p := IsPrimitiveRoot.coe_units_iff.mpr hζ
  have hs := cyclotomicCharacter.spec (L := D.L) D.p (n := 1) g.toRingEquiv (zetaL D : D.L)
    (by rw [pow_one]; exact hζ'.pow_eq_one)
  set c := (cyclotomicCharacter D.L D.p g.toRingEquiv).val.toZModPow 1 with hc
  change g (zetaL D : D.L) = _ at hs
  rw [hg] at hs
  have hlt : c.val < D.p := by
    have := ZMod.val_lt c
    simpa using this
  have hval : c.val = 1 := by
    have e : (zetaL D : D.L) ^ 1 = (zetaL D : D.L) ^ c.val := by rw [pow_one]; exact hs
    exact (hζ'.pow_inj hp.one_lt hlt e).symm
  have hc1 : c = 1 := by
    have : Fact (1 < D.p ^ 1) := ⟨by rw [pow_one]; exact hp.one_lt⟩
    apply ZMod.val_injective
    rw [hval, ZMod.val_one]
  set x : ℤ_[D.p] := (cyclotomicCharacter D.L D.p g.toRingEquiv : ℤ_[D.p]) with hx
  have h1 : x - 1 ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[D.p] →+* ZMod (D.p ^ 1)) := by
    rw [RingHom.mem_ker, map_sub, map_one]
    change c - 1 = 0
    rw [hc1, sub_self]
  rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
  exact h1

theorem zetaL_pow (hζ : IsPrimitiveRoot (zetaL D) D.p) : (zetaL D : D.L) ^ D.p = 1 :=
  (IsPrimitiveRoot.coe_units_iff.mpr hζ).pow_eq_one

theorem cyclotomicModP_inertia (hζ : IsPrimitiveRoot (zetaL D) D.p) (q : PrimeIdeal D.F)
    (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal) (P : Ideal (𝓞 D.L)) [P.LiesOver q.asIdeal]
    (g : Gal(D.L/D.F)) (hg : g ∈ P.inertia Gal(D.L/D.F)) : cyclotomicModP D g = 1 :=
  cyclotomicModP_eq_one D hζ g
    (inertia_fixes_root q P Fact.out hq g hg _ (zetaL_pow D hζ))

theorem cyclotomicModP_frobenius (hζ : IsPrimitiveRoot (zetaL D) D.p) (q : PrimeIdeal D.F)
    (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal) (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    (P : Ideal (𝓞 D.L)) [P.LiesOver q.asIdeal] (φ : Gal(D.L/D.F))
    (hφ : IsFrobenius D.L q P φ) : cyclotomicModP D φ = 1 :=
  cyclotomicModP_eq_one D hζ φ (frobenius_fixes_root q P Fact.out hq
    (by rw [card_quotient_eq_absNorm]; exact hN) φ hφ _ (zetaL_pow D hζ))

theorem zetaL_mem_residualField (T : Set (SpaceP D.p D.n)) :
    (zetaL D : D.L) ∈ residualField D T := by
  rw [residualField, IntermediateField.mem_fixedField_iff]
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact hg.2
  | one => rfl
  | mul g h _ _ hg hh => rw [AlgEquiv.mul_apply, hh, hg]
  | inv g _ hg =>
    calc g⁻¹ (zetaL D : D.L) = g⁻¹ (g (zetaL D : D.L)) := by rw [hg]
      _ = (zetaL D : D.L) := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem cyclotomicModP_residual (hζ : IsPrimitiveRoot (zetaL D) D.p)
    (T : Set (SpaceP D.p D.n)) (g : Gal(D.L/D.F))
    (hg : g ∈ (residualField D T).fixingSubgroup) : cyclotomicModP D g = 1 :=
  cyclotomicModP_eq_one D hζ g (by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    exact hg _ (zetaL_mem_residualField D T))

end B0199.Moment.CupProducts
