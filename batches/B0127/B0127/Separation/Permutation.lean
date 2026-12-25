module

public import B0127.Separation.SystemK
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

namespace B0127

def shear : Equiv.Perm (ZMod 2 × ZMod 2) where
  toFun v := (v.1 + v.2, v.2)
  invFun v := (v.1 + v.2, v.2)
  left_inv := by decide
  right_inv := by decide

@[simp] theorem shear_shear (v : ZMod 2 × ZMod 2) : shear (shear v) = v := shear.left_inv v

theorem add_add_self (v x : ZMod 2 × ZMod 2) : v + x + x = v := by
  revert v x
  decide

theorem shear_add_shear_left (v : ZMod 2 × ZMod 2) : shear (shear v + (1, 0)) = v + (1, 0) := by
  revert v
  decide

theorem shear_add_shear_right (v : ZMod 2 × ZMod 2) : shear (shear v + (0, 1)) = v + (1, 1) := by
  revert v
  decide

theorem add_translations (v : ZMod 2 × ZMod 2) : v + (1, 1) + (0, 1) + (1, 0) = v := by
  revert v
  decide

variable (m : ℕ)

abbrev Points : Type := ZMod (2 * m + 1) × (ZMod 2 × ZMod 2)

def twist (s : ZMod (2 * m + 1)) (v : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if Even s.valMinAbs then v else shear v

variable {m}

@[simp] theorem twist_twist (s : ZMod (2 * m + 1)) (v : ZMod 2 × ZMod 2) :
    twist m s (twist m s v) = v := by
  unfold twist
  split_ifs <;> simp

theorem shear_twist (s : ZMod (2 * m + 1)) (v : ZMod 2 × ZMod 2) :
    shear (twist m s v) = twist m s (shear v) := by
  unfold twist
  split_ifs <;> rfl

theorem two_mul_val_ne (s : ZMod (2 * m + 1)) : 2 * s.val ≠ 2 * m + 1 := by omega

theorem twist_neg (s : ZMod (2 * m + 1)) : twist m (-s) = twist m s := by
  funext v
  unfold twist
  simp only [ZMod.valMinAbs_neg_of_ne_half (two_mul_val_ne s), even_neg]

theorem valMinAbs_add_one {s : ZMod (2 * m + 1)} (hs : s ≠ (m : ZMod (2 * m + 1))) :
    (s + 1).valMinAbs = s.valMinAbs + 1 := by
  have hmem := ZMod.valMinAbs_mem_Ioc s
  have hne : s.valMinAbs ≠ m := fun h =>
    hs (by rw [← ZMod.coe_valMinAbs s, h]; exact Int.cast_natCast m)
  refine (ZMod.valMinAbs_spec (s + 1) (s.valMinAbs + 1)).mpr ⟨?_, ?_⟩
  · push_cast
    rfl
  · rw [Set.mem_Ioc] at hmem ⊢
    push_cast at hmem ⊢
    omega

theorem twist_neg_sub_one {s : ZMod (2 * m + 1)} (hs : s ≠ (m : ZMod (2 * m + 1)))
    (v : ZMod 2 × ZMod 2) : twist m (-s - 1) v = shear (twist m s v) := by
  have h1 : -s - 1 = -(s + 1) := by ring
  rw [h1, twist_neg]
  unfold twist
  simp only [valMinAbs_add_one hs, Int.even_add_one]
  split_ifs <;> simp_all

variable (m)

def translation (x : ZMod 2 × ZMod 2) : Equiv.Perm (Points m) where
  toFun u := (u.1, u.2 + x)
  invFun u := (u.1, u.2 + x)
  left_inv u := by simp [add_add_self]
  right_inv u := by simp [add_add_self]

def reflShear : Equiv.Perm (Points m) where
  toFun u := (-u.1, shear u.2)
  invFun u := (-u.1, shear u.2)
  left_inv u := by simp
  right_inv u := by simp

def reflShift : Equiv.Perm (Points m) where
  toFun u := (-u.1 - 1, u.2)
  invFun u := (-u.1 - 1, u.2)
  left_inv u := Prod.ext (show -(-u.1 - 1) - 1 = u.1 by ring) rfl
  right_inv u := Prod.ext (show -(-u.1 - 1) - 1 = u.1 by ring) rfl

theorem two_mul_succ : (2 : ZMod (2 * m + 1)) * (m + 1) = 1 := by
  have h : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  push_cast at h
  linear_combination h

def doubling : Equiv.Perm (Points m) where
  toFun u := (2 * u.1, twist m u.1 u.2)
  invFun u := ((m + 1) * u.1, twist m ((m + 1) * u.1) u.2)
  left_inv u := by
    have h : ((m : ZMod (2 * m + 1)) + 1) * (2 * u.1) = u.1 := by
      linear_combination u.1 * two_mul_succ m
    simp only [h, twist_twist, Prod.mk.eta]
  right_inv u := by
    have h : 2 * (((m : ZMod (2 * m + 1)) + 1) * u.1) = u.1 := by
      linear_combination u.1 * two_mul_succ m
    simp only [h, twist_twist, Prod.mk.eta]

variable {m}

theorem translation_apply (x : ZMod 2 × ZMod 2) (u : Points m) :
    translation m x u = (u.1, u.2 + x) := rfl

theorem reflShear_apply (u : Points m) : reflShear m u = (-u.1, shear u.2) := rfl

theorem reflShift_apply (u : Points m) : reflShift m u = (-u.1 - 1, u.2) := rfl

theorem doubling_apply (u : Points m) : doubling m u = (2 * u.1, twist m u.1 u.2) := rfl

theorem doubling_reflShear (u : Points m) :
    doubling m (reflShear m u) = reflShear m (doubling m u) := by
  refine Prod.ext ?_ ?_
  · show 2 * -u.1 = -(2 * u.1)
    ring
  · show twist m (-u.1) (shear u.2) = shear (twist m u.1 u.2)
    rw [twist_neg, shear_twist]

theorem doubling_reflShift {u : Points m} (hu : u.1 ≠ (m : ZMod (2 * m + 1))) :
    doubling m (reflShift m u) = reflShift m (reflShear m (reflShift m (doubling m u))) := by
  refine Prod.ext ?_ ?_
  · show 2 * (-u.1 - 1) = -(-(-(2 * u.1) - 1)) - 1
    ring
  · show twist m (-u.1 - 1) u.2 = shear (twist m u.1 u.2)
    exact twist_neg_sub_one hu u.2

end B0127
