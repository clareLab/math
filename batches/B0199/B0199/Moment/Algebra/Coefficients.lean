module

public import B0199.Moment.Algebra.Lattice
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.Module.LinearMap.End

public section

namespace B0199.Moment.Algebra

open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {Z : Module.End ℚ_[p] (SpaceP p n)}
  {T : AddSubgroup (SpaceP p n)}

noncomputable def unitPart (Z : Module.End ℚ_[p] (SpaceP p n)) : Module.End ℚ_[p] (SpaceP p n) :=
  (p : ℚ_[p])⁻¹ • (Z - 1) ^ (p - 1)

theorem lam_pow_eq_smul_unitPart (Z : Module.End ℚ_[p] (SpaceP p n)) :
    (Z - 1) ^ (p - 1) = (p : ℚ_[p]) • unitPart Z := by
  rw [unitPart, smul_smul, mul_inv_cancel₀ p_ne_zero, one_smul]

theorem prod_one_sub_pow_dvd :
    cyclotomic p ℤ ∣ ∏ k ∈ range (p - 1), (1 - (X : ℤ[X]) ^ (k + 1)) - C (p : ℤ) := by
  have hpos : 0 < p := hp.out.pos
  have hμ := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  have hμ' : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) (p - 1 + 1) := by
    rwa [Nat.sub_add_cancel hp.out.one_le]
  have e := hμ'.prod_one_sub_pow_eq_order
  rw [cyclotomic_eq_minpoly hμ hpos]
  apply minpoly.isIntegrallyClosed_dvd (hμ.isIntegral hpos)
  simp only [map_sub, map_prod, aeval_X, map_pow, map_one, map_natCast]
  rw [e]
  rw [Nat.cast_sub hp.out.one_le]
  ring

noncomputable def unitInvPoly (p : ℕ) : ℤ[X] :=
  ∏ k ∈ range (p - 1), (-∑ j ∈ range (k + 1), (X : ℤ[X]) ^ j)

set_option linter.unusedSectionVars false in
theorem prod_one_sub_pow_eq :
    ∏ k ∈ range (p - 1), (1 - (X : ℤ[X]) ^ (k + 1)) = (X - 1) ^ (p - 1) * unitInvPoly p := by
  rw [unitInvPoly, ← card_range (p - 1), ← prod_const, card_range, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rw [mul_neg, mul_geom_sum, neg_sub]

theorem aeval_cyclotomic_int_eq_zero (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) :
    aeval Z (cyclotomic p ℤ) = 0 := by
  rw [aeval_cyclotomic_int, geom_zero hZ]

theorem lam_pow_mul_unitInv (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) :
    (Z - 1) ^ (p - 1) * aeval Z (unitInvPoly p) = (p : Module.End ℚ_[p] (SpaceP p n)) := by
  obtain ⟨H, hH⟩ := prod_one_sub_pow_dvd (p := p)
  have e : (X - 1) ^ (p - 1) * unitInvPoly p = C (p : ℤ) + cyclotomic p ℤ * H := by
    rw [← prod_one_sub_pow_eq, ← hH]
    ring
  have := congrArg (aeval Z) e
  simp only [map_mul, map_add, map_pow, map_sub, aeval_X, map_one,
    aeval_cyclotomic_int_eq_zero hZ, zero_mul, add_zero, map_natCast] at this
  exact this

theorem unitPart_mul_unitInv (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) :
    unitPart Z * aeval Z (unitInvPoly p) = 1 := by
  rw [unitPart, smul_mul_assoc, lam_pow_mul_unitInv hZ, Algebra.smul_def,
    ← map_natCast (algebraMap ℚ_[p] (Module.End ℚ_[p] (SpaceP p n))) p, ← map_mul,
    inv_mul_cancel₀ p_ne_zero, map_one]

theorem commute_unitPart_aeval (f : ℤ[X]) : Commute (unitPart Z) (aeval Z f) := by
  rw [unitPart]
  refine Commute.smul_left ?_ _
  refine Commute.pow_left ?_ _
  exact ((commute_aeval f).sub_right (Commute.one_right _)).symm

theorem unitInv_mul_unitPart (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) :
    aeval Z (unitInvPoly p) * unitPart Z = 1 := by
  rw [← (commute_unitPart_aeval (unitInvPoly p)).eq, unitPart_mul_unitInv hZ]

theorem lam_pow_succ_sum (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) :
    ∑ m ∈ range p, (p.choose (m + 1) : Module.End ℚ_[p] (SpaceP p n)) * (Z - 1) ^ m = 0 := by
  have h1 : (Z - 1 + 1) ^ p = 1 := by
    rw [sub_add_cancel, pow_prime_eq_one hZ]
  rw [(Commute.one_right (Z - 1)).add_pow, sum_range_succ'] at h1
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_eq_right] at h1
  have h2 : (Z - 1) * ∑ m ∈ range p, (p.choose (m + 1) : Module.End ℚ_[p] (SpaceP p n)) *
      (Z - 1) ^ m = 0 := by
    rw [mul_sum, ← h1]
    refine sum_congr rfl fun m _ => ?_
    rw [(Nat.cast_commute _ _).eq, ← mul_assoc, ← pow_succ']
  have := congrArg (lamInv Z * ·) h2
  simp only [mul_zero, ← mul_assoc, lamInv_mul hZ, one_mul] at this
  exact this

theorem unitPart_eq (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) :
    unitPart Z = -∑ m ∈ range (p - 1),
      ((p.choose (m + 1) / p : ℕ) : Module.End ℚ_[p] (SpaceP p n)) * (Z - 1) ^ m := by
  have h' : ∑ m ∈ range (p - 1 + 1), (p.choose (m + 1) : Module.End ℚ_[p] (SpaceP p n)) *
      (Z - 1) ^ m = 0 := by
    rw [Nat.sub_add_cancel hp.out.one_le]
    exact lam_pow_succ_sum hZ
  rw [sum_range_succ, Nat.sub_add_cancel hp.out.one_le, Nat.choose_self, Nat.cast_one,
    one_mul] at h'
  have h := h'
  have hdiv : ∀ m ∈ range (p - 1), (p.choose (m + 1) : Module.End ℚ_[p] (SpaceP p n)) =
      (p : Module.End ℚ_[p] (SpaceP p n)) * ((p.choose (m + 1) / p : ℕ) : _) := by
    intro m hm
    rw [mem_range] at hm
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (hp.out.dvd_choose_self (Nat.succ_ne_zero m)
      (by omega))]
  rw [sum_congr rfl fun m hm => by rw [hdiv m hm, mul_assoc], ← mul_sum] at h
  have e1 := eq_neg_of_add_eq_zero_right h
  have e2 : (p : Module.End ℚ_[p] (SpaceP p n)) * ∑ m ∈ range (p - 1),
      ((p.choose (m + 1) / p : ℕ) : Module.End ℚ_[p] (SpaceP p n)) * (Z - 1) ^ m =
      (p : ℚ_[p]) • ∑ m ∈ range (p - 1),
      ((p.choose (m + 1) / p : ℕ) : Module.End ℚ_[p] (SpaceP p n)) * (Z - 1) ^ m := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [unitPart, e1, e2, smul_neg, smul_smul, inv_mul_cancel₀ p_ne_zero, one_smul]

set_option linter.deprecated false in
theorem unitPart_mem (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    {x : SpaceP p n} (hx : x ∈ T) : unitPart Z x ∈ T := by
  rw [unitPart_eq hZ, LinearMap.neg_apply, LinearMap.sum_apply]
  refine T.neg_mem (T.sum_mem fun m _ => ?_)
  rw [Module.End.mul_apply, Module.End.natCast_apply]
  exact T.nsmul_mem (lam_pow_mem hT m hx) _

theorem unitInv_mem (hT : IsZStableLattice Z T) {x : SpaceP p n} (hx : x ∈ T) :
    aeval Z (unitInvPoly p) x ∈ T :=
  aeval_int_mem hT _ hx

set_option linter.deprecated false in
theorem map_unitPart (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T) :
    T.map (unitPart Z).toAddMonoidHom = T := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact unitPart_mem hZ hT hy
  · intro hx
    refine ⟨aeval Z (unitInvPoly p) x, unitInv_mem hT hx, ?_⟩
    change unitPart Z (aeval Z (unitInvPoly p) x) = x
    rw [← Module.End.mul_apply, unitPart_mul_unitInv hZ, Module.End.one_apply]

set_option linter.deprecated false in
theorem map_Z (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T) :
    T.map Z.toAddMonoidHom = T := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hT.2 y hy
  · intro hx
    refine ⟨(Z ^ (p - 1)) x, pow_mem_of_mem hT _ hx, ?_⟩
    change Z ((Z ^ (p - 1)) x) = x
    rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hp.out.one_le,
      pow_prime_eq_one hZ, Module.End.one_apply]

theorem bijective_lam (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) : Function.Bijective ⇑(Z - 1) :=
  (Module.End.isUnit_iff _).mp (isUnit_iff_exists.mpr ⟨lamInv Z, mul_lamInv hZ, lamInv_mul hZ⟩)

theorem bijective_unitPart (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) :
    Function.Bijective ⇑(unitPart Z) :=
  (Module.End.isUnit_iff _).mp
    ⟨⟨unitPart Z, aeval Z (unitInvPoly p), unitPart_mul_unitInv hZ, unitInv_mul_unitPart hZ⟩, rfl⟩

theorem commute_unitPart (Z : Module.End ℚ_[p] (SpaceP p n)) : Commute (unitPart Z) Z := by
  rw [unitPart]
  exact Commute.smul_left (Commute.pow_left (Commute.sub_left (Commute.refl Z)
    (Commute.one_left Z)) _) _

set_option linter.deprecated false in
theorem p_smul_lamInv_pow_mem (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    {j : ℕ} (hj : j ≤ p - 1) {x : SpaceP p n} (hx : x ∈ T) :
    ((p : ℚ_[p]) • (lamInv Z ^ j)) x ∈ T := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hj
  have e : (p : ℚ_[p]) • lamInv Z ^ j = (Z - 1) ^ c * aeval Z (unitInvPoly p) := by
    have h1 : (Z - 1) ^ (p - 1) * aeval Z (unitInvPoly p) =
        (p : ℚ_[p]) • (1 : Module.End ℚ_[p] (SpaceP p n)) := by
      rw [lam_pow_mul_unitInv hZ, Nat.cast_smul_eq_nsmul, nsmul_one]
    rw [hc, pow_add] at h1
    have h2 := congrArg (lamInv Z ^ j * ·) h1
    simp only [← mul_assoc, lamInv_pow_mul hZ, one_mul, mul_smul_comm, mul_one] at h2
    exact h2.symm
  rw [e, Module.End.mul_apply]
  exact lam_pow_mem hT c (unitInv_mem hT hx)

end B0199.Moment.Algebra
