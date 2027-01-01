/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Nyll.JannsenWingberg.Profinite.FiniteBasis
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteIntegerPrimeProduct
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Global.ProfiniteIntegerFree

/-! # Powers by profinite integers

The power map is the continuous homomorphism from `ℤ̂` sending `1` to the given element.
The Chinese remainder isomorphism supplies the prime projections used in profinite relators.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open ClassFormation
open ProCGroups
open ProCGroups.FreeProC
open ClassFieldTower.Cohomology.ProfiniteInteger (isFreeProfinite isProfiniteCompletion)

universe u v

variable {G : Type u} {H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- The continuous homomorphism `ℤ̂ → G` taking `1` to `g`. -/
def profinitePowerHom (g : G) : ZHatMul →ₜ* G :=
  isProfiniteCompletion.liftAcrossUniverses ProC.hasOpenNormalBasisInClassAcrossUniverses_allFinite
    ⟨zpowersHom G g, continuous_of_discreteTopology⟩

/-- The power of `g` by a profinite integer. -/
def profinitePower (g : G) (e : ZHat) : G :=
  profinitePowerHom g (Multiplicative.ofAdd e)

/-- Profinite exponentiation agrees with ordinary integer powers. -/
@[simp] theorem profinitePower_intCast (g : G) (n : ℤ) : profinitePower g n = g ^ n := by
  let φ : Multiplicative ℤ →ₜ* G := ⟨zpowersHom G g, continuous_of_discreteTopology⟩
  exact DFunLike.congr_fun (isProfiniteCompletion.liftAcrossUniverses_spec
    ProC.hasOpenNormalBasisInClassAcrossUniverses_allFinite φ) (Multiplicative.ofAdd n)

/-- Profinite exponentiation agrees with the specified value on `1`. -/
@[simp] theorem profinitePower_one (g : G) : profinitePower g 1 = g := by
  simpa only [Int.cast_one, zpow_one] using profinitePower_intCast g 1

/-- Maps from the multiplicative profinite integers are determined by the image of `1`. -/
theorem zHatMul_continuousHom_ext {K : Type*} [Group K] [TopologicalSpace K] [T2Space K]
    {f g : ZHatMul →ₜ* K}
    (h : f (Multiplicative.ofAdd (1 : ZHat)) = g (Multiplicative.ofAdd (1 : ZHat))) :
    f = g := by
  apply Generation.continuousMonoidHom_ext_of_topologicallyGenerates
    isFreeProfinite.generates_range
  rintro _ ⟨i, rfl⟩
  cases i
  exact h

/-- The zero exponent evaluates to the identity. -/
@[simp] theorem profinitePower_zero (g : G) : profinitePower g 0 = 1 :=
  map_one (profinitePowerHom g)

/-- Addition of exponents corresponds to multiplication of powers. -/
theorem profinitePower_add (g : G) (a b : ZHat) :
    profinitePower g (a + b) = profinitePower g a * profinitePower g b :=
  map_mul (profinitePowerHom g) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

/-- The power map restricts to ordinary natural powers. -/
@[simp] theorem profinitePower_natCast (g : G) (n : ℕ) : profinitePower g n = g ^ n := by
  simpa only [Int.cast_natCast, zpow_natCast] using profinitePower_intCast g (n : ℤ)

/-- Profinite exponentiation takes the identity to the identity. -/
@[simp] theorem one_profinitePower (a : ZHat) : profinitePower (1 : G) a = 1 := by
  have h : profinitePowerHom (1 : G) = (1 : ZHatMul →ₜ* G) := by
    apply zHatMul_continuousHom_ext
    exact profinitePower_one (1 : G)
  exact DFunLike.congr_fun h (Multiplicative.ofAdd a)

/-- Profinite exponentiation commutes with taking an ordinary power of the base. -/
theorem profinitePower_pow (g : G) (n : ℕ) (a : ZHat) :
    profinitePower (g ^ n) a = (profinitePower g a) ^ n := by
  let k : ZHatMul →ₜ* G :=
    { toFun := fun b => (profinitePowerHom g b) ^ n
      map_one' := by rw [map_one, one_pow]
      map_mul' := fun b c => by
        rw [map_mul, (Commute.map (Commute.all b c) (profinitePowerHom g)).mul_pow]
      continuous_toFun := (profinitePowerHom g).continuous_toFun.pow _ }
  have hk : k = profinitePowerHom (g ^ n) := by
    apply zHatMul_continuousHom_ext
    change profinitePower g 1 ^ n = profinitePower (g ^ n) 1
    rw [profinitePower_one, profinitePower_one]
  exact (DFunLike.congr_fun hk (Multiplicative.ofAdd a)).symm

/-- A power is trivial if its exponent reduces to zero modulo an integer annihilating `g`. -/
theorem profinitePower_eq_one_of_reduction_eq_zero (g : G) {n : ℕ} (hn : 0 < n)
    (hg : g ^ n = 1) {e : ZHat} (he : zHatReduction n hn e = 0) :
    profinitePower g e = 1 := by
  have he' : e ∈ (zHatMulNat n).toAddMonoidHom.range := by
    rw [zHatMulNat_range_eq_ker_reduction n hn]
    exact he
  obtain ⟨a, rfl⟩ := he'
  change profinitePowerHom g ((Multiplicative.ofAdd a) ^ n) = 1
  rw [map_pow]
  change (profinitePower g a) ^ n = 1
  rw [← profinitePower_pow, hg, one_profinitePower]

/-- In a group in which `g ^ n = 1`, a profinite power can be evaluated modulo `n`. -/
theorem profinitePower_eq_pow_reduction (g : G) {n : ℕ} (hn : 0 < n)
    (hg : g ^ n = 1) (e : ZHat) :
    profinitePower g e = g ^ (zHatReduction n hn e).val := by
  let m := (zHatReduction n hn e).val
  have hne : NeZero n := ⟨hn.ne'⟩
  have hzero : zHatReduction n hn (e - (m : ZHat)) = 0 := by
    change zHatReductionRingHom n hn (e - (m : ZHat)) = 0
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val]
    exact sub_self _
  calc
    profinitePower g e = profinitePower g (e - (m : ZHat) + m) := by rw [sub_add_cancel]
    _ = g ^ m := by
      rw [profinitePower_add, profinitePower_eq_one_of_reduction_eq_zero g hn hg hzero,
        profinitePower_natCast, one_mul]

/-- Continuous homomorphisms commute with profinite exponentiation. -/
theorem map_profinitePower (f : G →ₜ* H) (g : G) (e : ZHat) :
    f (profinitePower g e) = profinitePower (f g) e := by
  have hk : f.comp (profinitePowerHom g) = profinitePowerHom (f g) := by
    apply zHatMul_continuousHom_ext
    change f (profinitePower g 1) = profinitePower (f g) 1
    rw [profinitePower_one, profinitePower_one]
  exact DFunLike.congr_fun hk (Multiplicative.ofAdd e)

/-- The idempotent of `ℤ̂` with `1` at the `q`-adic coordinate and `0` elsewhere. -/
def primeIdempotent (q : Nat.Primes) : ZHat := by
  classical
  exact zHatRingEquivProfiniteIntegerPrimeProduct.symm (fun r => if r = q then 1 else 0)

/-- The profinite exponent supported at `q` with prescribed `q`-adic coordinate `a`. -/
def primeExponent (q : Nat.Primes) [Fact q.1.Prime] (a : ℤ_[q.1]) : ZHat := by
  classical
  exact zHatRingEquivProfiniteIntegerPrimeProduct.symm
    (fun r => if h : r = q then h.symm ▸ a else 0)

/-- A natural number prime to `q` is a unit in `ℤ_q`. -/
theorem isUnit_padic_natCast (q n : ℕ) [Fact q.Prime] (hn : ¬ q ∣ n) :
    IsUnit (n : ℤ_[q]) := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hn

/-- A `q`-supported exponent reduces to zero modulo any positive integer prime to `q`. -/
theorem zHatReduction_primeExponent_eq_zero (q : Nat.Primes) [Fact q.1.Prime]
    {n : ℕ} (hn : 0 < n) (hqn : ¬ q.1 ∣ n) (a : ℤ_[q.1]) :
    zHatReduction n hn (primeExponent q a) = 0 := by
  classical
  let u := (isUnit_padic_natCast q.1 n hqn).unit
  let b : ℤ_[q.1] := (↑(u⁻¹) : ℤ_[q.1]) * a
  have hu : (↑u : ℤ_[q.1]) = n := (isUnit_padic_natCast q.1 n hqn).unit_spec
  have hmul : zHatMulNat n (primeExponent q b) = primeExponent q a := by
    let E := zHatRingEquivProfiniteIntegerPrimeProduct
    apply E.injective
    rw [zHatMulNat_apply, map_nsmul]
    change n • (E (E.symm _)) = E (E.symm _)
    rw [E.apply_symm_apply, E.apply_symm_apply]
    funext r
    by_cases hr : r = q
    · subst r
      simp only [Pi.smul_apply, ↓reduceDIte, nsmul_eq_mul, b, ← hu, ← mul_assoc,
        Units.mul_inv, one_mul]
    · simp only [Pi.smul_apply, hr, ↓reduceDIte, smul_zero]
  have hmem : primeExponent q a ∈ (zHatMulNat n).toAddMonoidHom.range :=
    ⟨primeExponent q b, hmul⟩
  rw [zHatMulNat_range_eq_ker_reduction n hn] at hmem
  exact hmem

/-- All `q`-supported powers vanish on an element of prime-to-`q` pro-order. -/
theorem profinitePower_primeExponent_eq_one (q : Nat.Primes) [Fact q.1.Prime]
    (g : G) (a : ℤ_[q.1])
    (hg : ∀ U : OpenNormalSubgroup G,
      ¬ q.1 ∣ orderOf (ProC.OpenNormalSubgroup.quotientProj U g)) :
    profinitePower g (primeExponent q a) = 1 := by
  apply ProC.OpenNormalSubgroup.eq_of_forall_quotientProj_eq
  intro U
  rw [map_one, map_profinitePower]
  exact profinitePower_eq_one_of_reduction_eq_zero _ (orderOf_pos _) (pow_orderOf_eq_one _)
    (zHatReduction_primeExponent_eq_zero q (orderOf_pos _) (hg U) a)

end JannsenWingberg
