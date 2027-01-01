module

public import B0199.Moment.Algebra.Coefficients
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

public section

namespace B0199.Moment.Algebra

open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {Z : Module.End ℚ_[p] (SpaceP p n)}
  {T : AddSubgroup (SpaceP p n)}

theorem pow_pred_mul (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) : Z ^ (p - 1) * Z = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, pow_prime_eq_one hZ]

theorem mul_pow_pred (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) : Z * Z ^ (p - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le, pow_prime_eq_one hZ]

set_option linter.deprecated false in
theorem adj_right (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0)
    {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)} (hβ : ∀ x y, β (Z x) (Z y) = β x y)
    (a b : SpaceP p n) : β a ((Z - 1) b) = -β ((Z ^ (p - 1)) ((Z - 1) a)) b := by
  have e1 : β a (Z b) = β ((Z ^ (p - 1)) a) b := by
    rw [← hβ ((Z ^ (p - 1)) a) b, ← Module.End.mul_apply, mul_pow_pred hZ, Module.End.one_apply]
  have e2 : (Z ^ (p - 1)) ((Z - 1) a) = a - (Z ^ (p - 1)) a := by
    rw [← Module.End.mul_apply, mul_sub, ← pow_succ, Nat.sub_add_cancel hp.out.one_le,
      pow_prime_eq_one hZ, mul_one, LinearMap.sub_apply, Module.End.one_apply]
  rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, e1, e2, map_sub, LinearMap.sub_apply]
  ring

theorem commute_pow_pred_lam (Z : Module.End ℚ_[p] (SpaceP p n)) (i j : ℕ) :
    Commute ((Z ^ (p - 1)) ^ i) ((Z - 1) ^ j) :=
  (((Commute.refl Z).pow_left (p - 1)).sub_right (Commute.one_right _)).pow_pow i j

set_option linter.deprecated false in
theorem adj_right_pow (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0)
    {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)} (hβ : ∀ x y, β (Z x) (Z y) = β x y) (j : ℕ)
    (a b : SpaceP p n) :
    β a (((Z - 1) ^ j) b) = (-1 : ℚ_[p]) ^ j * β (((Z ^ (p - 1)) ^ j * (Z - 1) ^ j) a) b := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih, adj_right hZ hβ]
    have e : (Z ^ (p - 1)) ((Z - 1) (((Z ^ (p - 1)) ^ j * (Z - 1) ^ j) a)) =
        (((Z ^ (p - 1)) ^ (j + 1) * ((Z - 1) ^ j * (Z - 1))) a) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply]
      congr 1
      rw [← pow_succ (Z - 1) j]
      have c : Commute (Z - 1) ((Z ^ (p - 1)) ^ j) :=
        (((Commute.refl Z).pow_left (p - 1)).sub_right (Commute.one_right _)).symm.pow_right j
      rw [mul_assoc, ← mul_assoc (Z - 1), c.eq, mul_assoc, ← mul_assoc, ← pow_succ',
        ← pow_succ']
    rw [e, pow_succ (-1 : ℚ_[p]) j]
    generalize β _ b = X
    ring

set_option linter.deprecated false in
theorem adj_left (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0)
    {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)} (hβ : ∀ x y, β (Z x) (Z y) = β x y)
    (a b : SpaceP p n) : β ((Z - 1) a) b = -β a ((Z ^ (p - 1)) ((Z - 1) b)) := by
  have e1 : β (Z a) b = β a ((Z ^ (p - 1)) b) := by
    rw [← hβ a ((Z ^ (p - 1)) b), ← Module.End.mul_apply Z (Z ^ (p - 1)), mul_pow_pred hZ,
      Module.End.one_apply]
  have e2 : (Z ^ (p - 1)) ((Z - 1) b) = b - (Z ^ (p - 1)) b := by
    rw [← Module.End.mul_apply, mul_sub, ← pow_succ, Nat.sub_add_cancel hp.out.one_le,
      pow_prime_eq_one hZ, mul_one, LinearMap.sub_apply, Module.End.one_apply]
  rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply, e1, e2, map_sub]
  ring

set_option linter.deprecated false in
theorem levelPairing_compat (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0)
    (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)) {i j : ℕ} (hij : i ≤ j) (x y : SpaceP p n) :
    levelPairing β Z j (((Z - 1) ^ (j - i)) x) y = levelPairing β Z i x y := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [levelPairing]
  rw [Nat.add_sub_cancel_left, pow_add, Module.End.mul_apply, lamInv_pow_apply hZ]

theorem norm_neg_one_pow_mul (j : ℕ) (a : ℚ_[p]) : ‖(-1 : ℚ_[p]) ^ j * a‖ = ‖a‖ := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

set_option linter.deprecated false in
theorem levelPairing_right_zero (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0)
    (hT : IsZStableLattice Z T) {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)}
    (hβ : ∀ x y, β (Z x) (Z y) = β x y) (hβT : ∀ x ∈ T, ∀ y ∈ T, ‖β x y‖ ≤ 1) {j : ℕ}
    {x y : SpaceP p n} (hx : x ∈ T) (hy : y ∈ lamPowSet Z T j) : levelPairing β Z j x y = 0 := by
  obtain ⟨w, hw, hwy⟩ := hy
  simp only [LinearMap.toAddMonoidHom_coe] at hwy
  subst hwy
  show (QuotientAddGroup.mk (β ((lamInv Z ^ j) x) (((Z - 1) ^ j) w)) : QpModZp p) = 0
  apply mk_eq_zero_of_norm_le
  rw [adj_right_pow hZ hβ, norm_neg_one_pow_mul, Module.End.mul_apply,
    lam_pow_apply hZ]
  rw [← pow_mul]
  exact hβT _ (pow_mem_of_mem hT _ hx) _ hw

set_option linter.deprecated false in
theorem levelPairingLaws : LevelPairingLaws := by
  intro p _ n Z T β hZ hT hβ hβT
  refine ⟨fun i j x y hij => levelPairing_compat hZ β hij x y, ?_, ?_, ?_,
    fun x y => ?_, ?_, ?_⟩
  · intro j x y x' y' hx hy hx' hy'
    rw [levelPairing_add_left, levelPairing_add_right, levelPairing_add_right,
      levelPairing_eq_zero hZ hβT hx' hy, levelPairing_eq_zero hZ hβT hx' (lamPowSet_le hT j hy'),
      levelPairing_right_zero hZ hT hβ hβT hx hy', add_zero, add_zero, add_zero]
  · intro j x y
    simp only [levelPairing]
    rw [← Module.End.mul_apply, ← ((commute_lamInv hZ (Commute.refl Z)).pow_right j).eq,
      Module.End.mul_apply, hβ]
  · intro j hj x hx y hy
    change p • (QuotientAddGroup.mk (β ((lamInv Z ^ j) x) y) : QpModZp p) = 0
    rw [← QuotientAddGroup.mk_nsmul]
    apply mk_eq_zero_of_norm_le
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_eq_mul,
      show (p : ℚ_[p]) * β ((lamInv Z ^ j) x) y = β (((p : ℚ_[p]) • lamInv Z ^ j) x) y by
        rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]]
    exact hβT _ (p_smul_lamInv_pow_mem hZ hT hj hx) _ hy
  · have := levelPairing_compat hZ β (show 1 ≤ 2 by norm_num) x y
    rwa [show 2 - 1 = 1 from rfl, pow_one] at this
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨(Z - 1) x, lam_mem hT hx, y, hy, ?_⟩
    have := levelPairing_compat hZ β (show 1 ≤ 2 by norm_num) x y
    rw [show 2 - 1 = 1 from rfl, pow_one] at this
    rwa [this]
  · intro s hs x hx y hy
    have hxy : x = (Z - 1) (lamInv Z x) := by
      rw [← Module.End.mul_apply, mul_lamInv hZ, Module.End.one_apply]
    have hyy : (Z - 1) (lamInv Z y) = y := by
      rw [← Module.End.mul_apply, mul_lamInv hZ, Module.End.one_apply]
    have e : β x (lamInv Z y) = -β (lamInv Z x) y - β (lamInv Z x) ((Z ^ (p - 1)) y - y) := by
      conv_lhs => rw [hxy]
      rw [adj_left hZ hβ, hyy, map_sub]
      ring
    have key : ‖β (lamInv Z x) ((Z ^ (p - 1)) y - y)‖ ≤ 1 := by
      have e2 : (Z ^ (p - 1)) y - y = (Z - 1) (-(Z ^ (p - 1)) y) := by
        rw [map_neg, LinearMap.sub_apply, Module.End.one_apply,
          ← Module.End.mul_apply Z (Z ^ (p - 1)), mul_pow_pred hZ, Module.End.one_apply]
        abel
      rw [e2, adj_right hZ hβ, ← Module.End.mul_apply (Z - 1) (lamInv Z), mul_lamInv hZ,
        Module.End.one_apply, norm_neg, map_neg, norm_neg]
      exact hβT _ (pow_mem_of_mem hT _ hx) _ (pow_mem_of_mem hT _ hy)
    simp only [levelPairing, pow_one]
    rw [hs, e, show (s • (-β (lamInv Z x) y - β (lamInv Z x) ((Z ^ (p - 1)) y - y)) : ℚ_[p]) =
      (-s) • β (lamInv Z x) y - s • β (lamInv Z x) ((Z ^ (p - 1)) y - y) by
        simp only [zsmul_eq_mul]; push_cast; ring]
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul,
      mk_eq_zero_of_norm_le key, smul_zero, sub_zero]

end B0199.Moment.Algebra
