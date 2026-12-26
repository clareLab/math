module

public import B0062.Group.Dyadic
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

namespace B0062

open Statements Multiplicative Matrix

open scoped commutatorElement

noncomputable section

noncomputable instance : DecidableEq Heis := Classical.decEq _

noncomputable instance : DecidableEq Z := Classical.decEq _

@[simp] theorem Heis.mul_v (a b : Heis) : (a * b).v = a.v + b.v := rfl

@[simp] theorem Heis.mul_t (a b : Heis) : (a * b).t = a.t + b.t := rfl

@[simp] theorem Heis.mul_z (a b : Heis) :
    (a * b).z = a.z + b.z + ((b.t • a.v : Fin 3 → D) : Z) := rfl

@[simp] theorem Heis.inv_v (a : Heis) : a⁻¹.v = -a.v := rfl

@[simp] theorem Heis.inv_t (a : Heis) : a⁻¹.t = -a.t := rfl

@[simp] theorem Heis.inv_z (a : Heis) : a⁻¹.z = -a.z + ((a.t • a.v : Fin 3 → D) : Z) := rfl

def zeta : Multiplicative Z →* Heis where
  toFun z := ⟨0, 0, toAdd z⟩
  map_one' := rfl
  map_mul' _ _ := by
    ext <;> simp

def vHom : Multiplicative (Fin 3 → D) →* Heis where
  toFun v := ⟨toAdd v, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by
    ext <;> simp

def tHom : Multiplicative D →* Heis where
  toFun t := ⟨0, toAdd t, 0⟩
  map_one' := rfl
  map_mul' _ _ := by
    ext <;> simp

@[simp] theorem zeta_v (z : Multiplicative Z) : (zeta z).v = 0 := rfl

@[simp] theorem zeta_t (z : Multiplicative Z) : (zeta z).t = 0 := rfl

@[simp] theorem zeta_z (z : Multiplicative Z) : (zeta z).z = toAdd z := rfl

@[simp] theorem vHom_v (v : Multiplicative (Fin 3 → D)) : (vHom v).v = toAdd v := rfl

@[simp] theorem vHom_t (v : Multiplicative (Fin 3 → D)) : (vHom v).t = 0 := rfl

@[simp] theorem vHom_z (v : Multiplicative (Fin 3 → D)) : (vHom v).z = 0 := rfl

@[simp] theorem tHom_v (t : Multiplicative D) : (tHom t).v = 0 := rfl

@[simp] theorem tHom_t (t : Multiplicative D) : (tHom t).t = toAdd t := rfl

@[simp] theorem tHom_z (t : Multiplicative D) : (tHom t).z = 0 := rfl

theorem zeta_injective : Function.Injective zeta := fun _ _ h =>
  toAdd.injective (congrArg Heis.z h)

theorem zeta_comm (z : Multiplicative Z) (x : Heis) : Commute (zeta z) x := by
  show zeta z * x = x * zeta z
  ext <;> simp [add_comm]

theorem commutator_vHom_tHom (v : Fin 3 → D) (t : D) :
    ⁅vHom (ofAdd v), tHom (ofAdd t)⁆ = zeta (ofAdd ((t • v : Fin 3 → D) : Z)) := by
  rw [commutatorElement_def]
  ext <;> simp

theorem eq_vHom_mul_tHom_mul_zeta (x : Heis) :
    x = vHom (ofAdd x.v) * tHom (ofAdd x.t) *
      zeta (ofAdd (x.z - ((x.t • x.v : Fin 3 → D) : Z))) := by
  apply Heis.ext
  · simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]
  · simp only [Heis.mul_z, Heis.mul_v, vHom_v, vHom_z, tHom_v, tHom_t, tHom_z, zeta_t, zeta_z,
      toAdd_ofAdd, zero_smul, QuotientAddGroup.mk_zero]
    abel

@[simp] theorem dilation_v (x : Heis) : (dilation x).v = (2 : D) • x.v := rfl

@[simp] theorem dilation_t (x : Heis) : (dilation x).t = half * x.t := rfl

@[simp] theorem dilation_z (x : Heis) : (dilation x).z = x.z := rfl

theorem dilation_zeta (z : Multiplicative Z) : dilation (zeta z) = zeta z := by
  ext <;> simp

theorem dilation_tHom (t : D) : dilation (tHom (ofAdd t)) = tHom (ofAdd (half * t)) := by
  ext <;> simp

theorem dilation_vHom (v : Fin 3 → D) : dilation (vHom (ofAdd v)) = vHom (ofAdd ((2 : D) • v)) := by
  ext <;> simp

theorem dilation_inv_vHom (v : Fin 3 → D) :
    dilation⁻¹ (vHom (ofAdd v)) = vHom (ofAdd (half • v)) := by
  rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, dilation_vHom, smul_smul, two_mul_half, one_smul]

theorem dilation_pow_tHom (k : ℕ) (t : D) :
    (dilation ^ k) (tHom (ofAdd t)) = tHom (ofAdd (half ^ k * t)) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, dilation_tHom, ← mul_assoc, ← pow_succ']

theorem dilation_inv_pow_vHom (k : ℕ) (v : Fin 3 → D) :
    (dilation⁻¹ ^ k) (vHom (ofAdd v)) = vHom (ofAdd (half ^ k • v)) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, dilation_inv_vHom, smul_smul, ← pow_succ']

theorem zpow_apply_eq_self {H : Type*} [Group H] {f : MulAut H} {x : H} (h : f x = x) (k : ℤ) :
    (f ^ k) x = x := by
  have hs : f⁻¹ x = x := by
    rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, h]
  induction k with
  | zero => simp
  | succ n ih => rw [zpow_add_one, MulAut.mul_apply, h, ih]
  | pred n ih => rw [zpow_sub_one, MulAut.mul_apply, hs, ih]

theorem dilation_zpow_zeta (k : ℤ) (z : Multiplicative Z) : (dilation ^ k) (zeta z) = zeta z :=
  zpow_apply_eq_self (dilation_zeta z) k

@[simp] theorem act_v (i : Fin 4) (x : Heis) : (act i x).v = mA i *ᵥ x.v := rfl

@[simp] theorem act_t (i : Fin 4) (x : Heis) : (act i x).t = x.t := rfl

@[simp] theorem act_z (i : Fin 4) (x : Heis) : (act i x).z = zmap (mA i) (mA_e₀ i) x.z := rfl

theorem act_zeta (i : Fin 4) (z : Z) :
    act i (zeta (ofAdd z)) = zeta (ofAdd (zmap (mA i) (mA_e₀ i) z)) := by
  ext <;> simp

end

end B0062
