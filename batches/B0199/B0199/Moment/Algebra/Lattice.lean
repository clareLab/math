module

public import B0199.Moment.Algebra.Conditions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.Module

public section

namespace B0199.Moment.Algebra

open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {Z : Module.End ℚ_[p] (SpaceP p n)}
  {T : AddSubgroup (SpaceP p n)}

theorem aeval_geom (Z : Module.End ℚ_[p] (SpaceP p n)) (m : ℕ) :
    aeval Z (∑ i ∈ range m, (X : ℤ[X]) ^ i) = ∑ i ∈ range m, Z ^ i := by
  simp [map_sum]

theorem aeval_cyclotomic_int (Z : Module.End ℚ_[p] (SpaceP p n)) :
    aeval Z (cyclotomic p ℤ) = ∑ i ∈ range p, Z ^ i := by
  rw [cyclotomic_prime, aeval_geom]

theorem aeval_cyclotomic_padic (Z : Module.End ℚ_[p] (SpaceP p n)) :
    aeval Z (cyclotomic p ℚ_[p]) = ∑ i ∈ range p, Z ^ i := by
  simp [cyclotomic_prime, map_sum]

theorem geom_zero (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) : ∑ i ∈ range p, Z ^ i = 0 := by
  rw [← aeval_cyclotomic_padic, hZ]

theorem pow_prime_eq_one (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) : Z ^ p = 1 := by
  have h := geom_sum_mul Z p
  rw [geom_zero hZ, zero_mul] at h
  exact (sub_eq_zero.mp h.symm)

theorem commute_lam (Z : Module.End ℚ_[p] (SpaceP p n)) (j : ℕ) : Commute (Z - 1) (Z ^ j) :=
  (Commute.sub_left (Commute.refl Z) (Commute.one_left Z)).pow_right j

theorem lam_mul_aux (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) :
    (∑ i ∈ range p, ∑ j ∈ range i, Z ^ j) * (Z - 1) = -(p : Module.End ℚ_[p] (SpaceP p n)) := by
  rw [sum_mul]
  simp_rw [geom_sum_mul]
  rw [sum_sub_distrib, geom_zero hZ, sum_const, card_range, zero_sub, nsmul_one]

theorem p_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero

theorem smul_neg_natCast :
    (-(p : ℚ_[p])⁻¹) • (-(p : Module.End ℚ_[p] (SpaceP p n))) = 1 := by
  rw [Algebra.smul_def, ← map_natCast (algebraMap ℚ_[p] (Module.End ℚ_[p] (SpaceP p n))) p,
    ← map_neg, ← map_mul, neg_mul_neg, inv_mul_cancel₀ p_ne_zero, map_one]

noncomputable def lamUnit (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) :
    (Module.End ℚ_[p] (SpaceP p n))ˣ where
  val := Z - 1
  inv := (-(p : ℚ_[p])⁻¹) • ∑ i ∈ range p, ∑ j ∈ range i, Z ^ j
  val_inv := by
    have c : Commute (Z - 1) (∑ i ∈ range p, ∑ j ∈ range i, Z ^ j) :=
      Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => commute_lam Z j
    rw [mul_smul_comm, c.eq, lam_mul_aux hZ, smul_neg_natCast]
  inv_val := by
    rw [smul_mul_assoc, lam_mul_aux hZ, smul_neg_natCast]

theorem lamInv_eq (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) :
    lamInv Z = ↑(lamUnit hZ)⁻¹ := by
  rw [lamInv, show Z - 1 = ↑(lamUnit hZ) from rfl, Ring.inverse_unit]

theorem lamInv_mul (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) : lamInv Z * (Z - 1) = 1 := by
  rw [lamInv_eq hZ]
  exact (lamUnit hZ).inv_val

theorem mul_lamInv (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) : (Z - 1) * lamInv Z = 1 := by
  rw [lamInv_eq hZ]
  exact (lamUnit hZ).val_inv

theorem lamInv_pow_mul (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (j : ℕ) :
    lamInv Z ^ j * (Z - 1) ^ j = 1 := by
  rw [lamInv_eq hZ, show Z - 1 = ↑(lamUnit hZ) from rfl, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]

theorem mul_lamInv_pow (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (j : ℕ) :
    (Z - 1) ^ j * lamInv Z ^ j = 1 := by
  rw [lamInv_eq hZ, show Z - 1 = ↑(lamUnit hZ) from rfl, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]

set_option linter.deprecated false in
theorem lamInv_pow_apply (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (j : ℕ) (x : SpaceP p n) :
    (lamInv Z ^ j) (((Z - 1) ^ j) x) = x := by
  rw [← Module.End.mul_apply, lamInv_pow_mul hZ, Module.End.one_apply]

set_option linter.deprecated false in
theorem lam_pow_apply (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (j : ℕ) (x : SpaceP p n) :
    ((Z - 1) ^ j) ((lamInv Z ^ j) x) = x := by
  rw [← Module.End.mul_apply, mul_lamInv_pow hZ, Module.End.one_apply]

theorem commute_lamInv (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) {A : Module.End ℚ_[p] (SpaceP p n)}
    (h : Commute A Z) : Commute A (lamInv Z) := by
  rw [lamInv_eq hZ]
  exact Commute.units_inv_right (h.sub_right (Commute.one_right A))

theorem commute_lam_of (A : Module.End ℚ_[p] (SpaceP p n)) (h : Commute A Z) :
    Commute A (Z - 1) :=
  h.sub_right (Commute.one_right A)

set_option linter.deprecated false in
theorem pow_mem_of_mem (hT : IsZStableLattice Z T) (j : ℕ) {x : SpaceP p n} (hx : x ∈ T) :
    (Z ^ j) x ∈ T := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hT.2 _ ih

theorem aeval_int_mem (hT : IsZStableLattice Z T) (f : ℤ[X]) {x : SpaceP p n} (hx : x ∈ T) :
    (aeval Z f) x ∈ T := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply]
    exact T.add_mem hf hg
  | monomial k a =>
    rw [aeval_monomial, show algebraMap ℤ (Module.End ℚ_[p] (SpaceP p n)) a = a • 1 by
      simp, smul_mul_assoc, one_mul, LinearMap.smul_apply]
    exact T.zsmul_mem (pow_mem_of_mem hT k hx) a

set_option linter.deprecated false in
theorem lam_mem (hT : IsZStableLattice Z T) {x : SpaceP p n} (hx : x ∈ T) :
    (Z - 1) x ∈ T := by
  rw [LinearMap.sub_apply, Module.End.one_apply]
  exact T.sub_mem (hT.2 x hx) hx

set_option linter.deprecated false in
theorem lam_pow_mem (hT : IsZStableLattice Z T) (j : ℕ) {x : SpaceP p n} (hx : x ∈ T) :
    ((Z - 1) ^ j) x ∈ T := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact lam_mem hT ih

theorem mem_lamPowSet (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (k : ℕ) (x : SpaceP p n) :
    x ∈ lamPowSet Z T k ↔ (lamInv Z ^ k) x ∈ T := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (lamInv Z ^ k) (((Z - 1) ^ k) y) ∈ T
    rwa [lamInv_pow_apply hZ]
  · intro h
    exact ⟨_, h, lam_pow_apply hZ k x⟩

theorem lamPowSet_zero (T : AddSubgroup (SpaceP p n)) : lamPowSet Z T 0 = T := by
  ext x
  simp [lamPowSet, AddSubgroup.mem_map]

set_option linter.deprecated false in
theorem lam_pow_mem_lamPowSet (a k : ℕ)
    {x : SpaceP p n} (hx : x ∈ lamPowSet Z T k) : ((Z - 1) ^ a) x ∈ lamPowSet Z T (a + k) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, hy, ?_⟩
  change ((Z - 1) ^ (a + k)) y = ((Z - 1) ^ a) (((Z - 1) ^ k) y)
  rw [pow_add, Module.End.mul_apply]

set_option linter.deprecated false in
theorem lamPowSet_mono (hT : IsZStableLattice Z T) {a b : ℕ} (h : a ≤ b) :
    lamPowSet Z T b ≤ lamPowSet Z T a := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨((Z - 1) ^ c) y, lam_pow_mem hT c hy, ?_⟩
  change ((Z - 1) ^ a) (((Z - 1) ^ c) y) = ((Z - 1) ^ (a + c)) y
  rw [pow_add, Module.End.mul_apply]

theorem lamPowSet_le (hT : IsZStableLattice Z T) (k : ℕ) : lamPowSet Z T k ≤ T := by
  have := lamPowSet_mono hT (Nat.zero_le k)
  rwa [lamPowSet_zero] at this

set_option linter.deprecated false in
theorem commute_mem_lamPowSet (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0)
    {A : Module.End ℚ_[p] (SpaceP p n)} (hA : ∀ x ∈ T, A x ∈ T) (hc : Commute A Z) (k : ℕ)
    {x : SpaceP p n} (hx : x ∈ lamPowSet Z T k) : A x ∈ lamPowSet Z T k := by
  rw [mem_lamPowSet hZ] at hx ⊢
  rw [← Module.End.mul_apply, ← ((commute_lamInv hZ hc).pow_right k).eq, Module.End.mul_apply]
  exact hA _ hx

theorem commute_aeval (f : ℤ[X]) : Commute (aeval Z f) Z := by
  have h : Commute (aeval Z f) (aeval Z (X : ℤ[X])) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  rwa [aeval_X] at h

theorem aeval_mem_lamPowSet (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    (f : ℤ[X]) (k : ℕ) {x : SpaceP p n} (hx : x ∈ lamPowSet Z T k) :
    (aeval Z f) x ∈ lamPowSet Z T k :=
  commute_mem_lamPowSet hZ (fun _ hy => aeval_int_mem hT f hy)
    (commute_aeval f) k hx

theorem mk_eq_zero_of_norm_le {a : ℚ_[p]} (h : ‖a‖ ≤ 1) :
    (QuotientAddGroup.mk a : QpModZp p) = 0 :=
  (QuotientAddGroup.eq_zero_iff a).mpr ((PadicInt.mem_subring_iff p).mpr h)

theorem levelPairing_eq_zero (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0)
    {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)} (hβT : ∀ x ∈ T, ∀ y ∈ T, ‖β x y‖ ≤ 1)
    {j : ℕ} {x y : SpaceP p n} (hx : x ∈ lamPowSet Z T j) (hy : y ∈ T) :
    levelPairing β Z j x y = 0 := by
  rw [mem_lamPowSet hZ] at hx
  exact mk_eq_zero_of_norm_le (hβT _ hx _ hy)

theorem levelPairing_add_left (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (j : ℕ) (x x' y : SpaceP p n) :
    levelPairing β Z j (x + x') y = levelPairing β Z j x y + levelPairing β Z j x' y := by
  simp [levelPairing, map_add, LinearMap.add_apply]

theorem levelPairing_add_right (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (j : ℕ) (x y y' : SpaceP p n) :
    levelPairing β Z j x (y + y') = levelPairing β Z j x y + levelPairing β Z j x y' := by
  simp [levelPairing, map_add]

end B0199.Moment.Algebra
