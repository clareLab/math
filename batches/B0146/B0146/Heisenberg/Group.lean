module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0146

@[ext]
structure TensorHeisenbergGroup (I J : Type*) where
  x : I → ZMod 2
  y : J → ZMod 2
  z : I → J → ZMod 2

namespace TensorHeisenbergGroup

variable {I J : Type*}

instance : Mul (TensorHeisenbergGroup I J) :=
  ⟨fun a b => ⟨a.x + b.x, a.y + b.y, fun i j => a.z i j + b.z i j + a.x i * b.y j⟩⟩

instance : One (TensorHeisenbergGroup I J) :=
  ⟨⟨0, 0, fun _ _ => 0⟩⟩

instance : Inv (TensorHeisenbergGroup I J) :=
  ⟨fun a => ⟨a.x, a.y, fun i j => a.z i j + a.x i * a.y j⟩⟩

@[simp] theorem mul_x (a b : TensorHeisenbergGroup I J) : (a * b).x = a.x + b.x := rfl

@[simp] theorem mul_y (a b : TensorHeisenbergGroup I J) : (a * b).y = a.y + b.y := rfl

@[simp] theorem mul_z (a b : TensorHeisenbergGroup I J) (i : I) (j : J) :
    (a * b).z i j = a.z i j + b.z i j + a.x i * b.y j := rfl

@[simp] theorem one_x : (1 : TensorHeisenbergGroup I J).x = 0 := rfl

@[simp] theorem one_y : (1 : TensorHeisenbergGroup I J).y = 0 := rfl

@[simp] theorem one_z (i : I) (j : J) : (1 : TensorHeisenbergGroup I J).z i j = 0 := rfl

@[simp] theorem inv_x (a : TensorHeisenbergGroup I J) : a⁻¹.x = a.x := rfl

@[simp] theorem inv_y (a : TensorHeisenbergGroup I J) : a⁻¹.y = a.y := rfl

@[simp] theorem inv_z (a : TensorHeisenbergGroup I J) (i : I) (j : J) :
    a⁻¹.z i j = a.z i j + a.x i * a.y j := rfl

theorem two_eq_zero_zmod_two : (2 : ZMod 2) = 0 := rfl

instance : Group (TensorHeisenbergGroup I J) where
  mul_assoc a b c := by
    refine TensorHeisenbergGroup.ext ?_ ?_ ?_
    · simp [add_assoc]
    · simp [add_assoc]
    · funext i j
      simp only [mul_z, mul_x, mul_y, Pi.add_apply]
      ring
  one_mul a := by
    refine TensorHeisenbergGroup.ext ?_ ?_ ?_
    · simp
    · simp
    · funext i j
      simp
  mul_one a := by
    refine TensorHeisenbergGroup.ext ?_ ?_ ?_
    · simp
    · simp
    · funext i j
      simp
  inv_mul_cancel a := by
    refine TensorHeisenbergGroup.ext ?_ ?_ ?_
    · funext i
      simp only [mul_x, inv_x, Pi.add_apply, one_x, Pi.zero_apply]
      linear_combination a.x i * two_eq_zero_zmod_two
    · funext j
      simp only [mul_y, inv_y, Pi.add_apply, one_y, Pi.zero_apply]
      linear_combination a.y j * two_eq_zero_zmod_two
    · funext i j
      simp only [mul_z, inv_z, inv_x, one_z]
      linear_combination (a.z i j + a.x i * a.y j) * two_eq_zero_zmod_two

def equivProd : TensorHeisenbergGroup I J ≃ (I → ZMod 2) × (J → ZMod 2) × (I → J → ZMod 2) where
  toFun a := (a.x, a.y, a.z)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def coordinates (a : TensorHeisenbergGroup I J) : I ⊕ J ⊕ (I × J) → ZMod 2 :=
  Sum.elim a.x (Sum.elim a.y fun p => a.z p.1 p.2)

theorem coordinates_injective :
    Function.Injective (coordinates : TensorHeisenbergGroup I J → I ⊕ J ⊕ (I × J) → ZMod 2) := by
  intro a b h
  ext i
  · exact congrFun h (Sum.inl i)
  · exact congrFun h (Sum.inr (Sum.inl i))
  · exact congrFun h (Sum.inr (Sum.inr (i, _)))

def coordinateEquiv : TensorHeisenbergGroup I J ≃ (I ⊕ J ⊕ (I × J) → ZMod 2) where
  toFun := coordinates
  invFun f := ⟨fun i => f (Sum.inl i), fun j => f (Sum.inr (Sum.inl j)),
    fun i j => f (Sum.inr (Sum.inr (i, j)))⟩
  left_inv _ := rfl
  right_inv f := by
    funext c
    rcases c with i | j | ⟨i, j⟩ <;> rfl

theorem one_z_eq : (1 : TensorHeisenbergGroup I J).z = fun _ _ => 0 := rfl

variable [DecidableEq I] [DecidableEq J]

def singleX (i : I) : TensorHeisenbergGroup I J :=
  ⟨Pi.single i 1, 0, fun _ _ => 0⟩

def singleY (j : J) : TensorHeisenbergGroup I J :=
  ⟨0, Pi.single j 1, fun _ _ => 0⟩

def singleZ (i : I) (j : J) : TensorHeisenbergGroup I J :=
  ⟨0, 0, Pi.single i (Pi.single j 1)⟩

def singleXY (i : I) (j : J) : TensorHeisenbergGroup I J :=
  ⟨Pi.single i 1, Pi.single j 1, fun _ _ => 0⟩

variable [Fintype I] [Fintype J]

instance : Fintype (TensorHeisenbergGroup I J) :=
  Fintype.ofEquiv _ equivProd.symm

instance : DecidableEq (TensorHeisenbergGroup I J) :=
  equivProd.decidableEq

theorem card_eq :
    Fintype.card (TensorHeisenbergGroup I J) =
      2 ^ (Fintype.card I + Fintype.card J + Fintype.card I * Fintype.card J) := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fun, ZMod.card]
  ring

theorem natCard_eq :
    Nat.card (TensorHeisenbergGroup I J) =
      2 ^ (Fintype.card I + Fintype.card J + Fintype.card I * Fintype.card J) := by
  rw [Nat.card_eq_fintype_card, card_eq]

end TensorHeisenbergGroup

end B0146
