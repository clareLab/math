module

public import B0192.Rational.Evaluation
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Units.Hom

@[expose] public section

namespace B0192

noncomputable section

variable {D : Type*} [DivisionRing D]

def extendedAdd : Option D → Option D → Option D
  | some a, some b => some (a + b)
  | _, _ => none

def extendedMul : Option D → Option D → Option D
  | some a, some b => some (a * b)
  | _, _ => none

open Classical in
def extendedInv : Option D → Option D
  | some a => if a = 0 then none else some a⁻¹
  | none => none

@[simp] theorem extendedAdd_some (a b : D) : extendedAdd (some a) (some b) = some (a + b) := rfl

@[simp] theorem extendedAdd_none_left (x : Option D) : extendedAdd none x = none := rfl

@[simp] theorem extendedAdd_none_right (x : Option D) : extendedAdd x none = none := by
  cases x <;> rfl

@[simp] theorem extendedMul_some (a b : D) : extendedMul (some a) (some b) = some (a * b) := rfl

@[simp] theorem extendedMul_none_left (x : Option D) : extendedMul none x = none := rfl

@[simp] theorem extendedMul_none_right (x : Option D) : extendedMul x none = none := by
  cases x <;> rfl

@[simp] theorem extendedInv_none : extendedInv (none : Option D) = none := rfl

theorem extendedInv_some_of_ne {a : D} (ha : a ≠ 0) : extendedInv (some a) = some a⁻¹ := by
  simp [extendedInv, ha]

theorem extendedInv_some_zero : extendedInv (some (0 : D)) = none := by
  simp [extendedInv]

theorem extendedAdd_assoc (a b c : Option D) :
    extendedAdd (extendedAdd a b) c = extendedAdd a (extendedAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [add_assoc]

theorem extendedAdd_comm (a b : Option D) : extendedAdd a b = extendedAdd b a := by
  cases a <;> cases b <;> simp [add_comm]

theorem extendedAdd_zero_left (a : Option D) : extendedAdd (some 0) a = a := by
  cases a <;> simp

theorem extendedAdd_zero_right (a : Option D) : extendedAdd a (some 0) = a := by
  cases a <;> simp

theorem extendedMul_assoc (a b c : Option D) :
    extendedMul (extendedMul a b) c = extendedMul a (extendedMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [mul_assoc]

theorem extendedMul_one_left (a : Option D) : extendedMul (some 1) a = a := by
  cases a <;> simp

theorem extendedMul_one_right (a : Option D) : extendedMul a (some 1) = a := by
  cases a <;> simp

theorem extendedMul_extendedAdd (a b c : Option D) :
    extendedMul a (extendedAdd b c) = extendedAdd (extendedMul a b) (extendedMul a c) := by
  cases a <;> cases b <;> cases c <;> simp [mul_add]

theorem extendedAdd_extendedMul (a b c : Option D) :
    extendedMul (extendedAdd a b) c = extendedAdd (extendedMul a c) (extendedMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [add_mul]

variable (D) in
@[instance_reducible]
def extendedAddCommMonoid : AddCommMonoid (Option D) where
  add := extendedAdd
  zero := some 0
  add_assoc := extendedAdd_assoc
  zero_add := extendedAdd_zero_left
  add_zero := extendedAdd_zero_right
  add_comm := extendedAdd_comm
  nsmul n x := @nsmulRec (Option D) ⟨some 0⟩ ⟨extendedAdd⟩ n x
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

variable (D) in
@[instance_reducible]
def extendedMonoid : Monoid (Option D) where
  mul := extendedMul
  one := some 1
  mul_assoc := extendedMul_assoc
  one_mul := extendedMul_one_left
  mul_one := extendedMul_one_right

attribute [local instance] extendedAddCommMonoid extendedMonoid

theorem extended_add_def (x y : Option D) : x + y = extendedAdd x y := rfl

theorem extended_mul_def (x y : Option D) : x * y = extendedMul x y := rfl

theorem extended_zero_def : (0 : Option D) = some 0 := rfl

theorem extended_one_def : (1 : Option D) = some 1 := rfl

variable {U : Type*} [Group U]

def extendedUnitHom (φ : U →* Dˣ) : U →* Option D where
  toFun u := some (φ u : D)
  map_one' := by rw [map_one, Units.val_one]; rfl
  map_mul' u v := by rw [map_mul, Units.val_mul]; rfl

theorem extendedInv_unit_mul_unit (a b : Dˣ) (r : Option D) :
    extendedInv (extendedMul (extendedMul (some (a : D)) r) (some (b : D))) =
      extendedMul (extendedMul (some ((b⁻¹ : Dˣ) : D)) (extendedInv r))
        (some ((a⁻¹ : Dˣ) : D)) := by
  cases r with
  | none => rfl
  | some x =>
    by_cases hx : x = 0
    · subst hx
      simp [extendedInv_some_zero]
    · have hne : (a : D) * x * b ≠ 0 := mul_ne_zero (mul_ne_zero a.ne_zero hx) b.ne_zero
      simp only [extendedMul_some]
      rw [extendedInv_some_of_ne hne, extendedInv_some_of_ne hx, extendedMul_some,
        extendedMul_some, mul_inv_rev, mul_inv_rev, Units.val_inv_eq_inv_val,
        Units.val_inv_eq_inv_val, mul_assoc]

@[instance_reducible]
def extendedRationalSemiring (φ : U →* Dˣ) : RationalSemiring U (Option D) where
  left_distrib := extendedMul_extendedAdd
  right_distrib := extendedAdd_extendedMul
  unitHom := extendedUnitHom φ
  star := extendedInv
  star_unit_mul_unit u v r := by
    change extendedInv (extendedMul (extendedMul (some (φ u : D)) r) (some (φ v : D))) =
      extendedMul (extendedMul (some (φ v⁻¹ : D)) (extendedInv r)) (some (φ u⁻¹ : D))
    rw [map_inv, map_inv]
    exact extendedInv_unit_mul_unit (φ u) (φ v) r

variable (φ : U →* Dˣ)

def RationalTerm.value (t : RationalTerm U) : Option D :=
  letI := extendedRationalSemiring φ
  t.eval

def RationalMonomial.value (m : RationalMonomial U) : Option D :=
  letI := extendedRationalSemiring φ
  m.eval

namespace RationalTerm

theorem value_mono (m : RationalMonomial U) : (mono m).value φ = m.value φ :=
  rfl

theorem value_add (m : RationalMonomial U) (t : RationalTerm U) :
    (add m t).value φ = extendedAdd (m.value φ) (t.value φ) :=
  rfl

theorem value_append (t t' : RationalTerm U) :
    (t.append t').value φ = extendedAdd (t.value φ) (t'.value φ) := by
  let _ := extendedRationalSemiring φ
  exact eval_append t t'

theorem value_mul (t t' : RationalTerm U) :
    (t.mul t').value φ = extendedMul (t.value φ) (t'.value φ) := by
  let _ := extendedRationalSemiring φ
  exact eval_mul t t'

theorem value_star (t : RationalTerm U) : t.star.value φ = extendedInv (t.value φ) := by
  let _ := extendedRationalSemiring φ
  exact eval_star t

theorem value_ofUnit (u : U) : (ofUnit u).value φ = some (φ u : D) :=
  rfl

theorem value_mulLeft (u : U) (t : RationalTerm U) :
    (t.mulLeft u).value φ = extendedMul (some (φ u : D)) (t.value φ) := by
  let _ := extendedRationalSemiring φ
  exact eval_mulLeft u t

theorem value_mulRight (v : U) (t : RationalTerm U) :
    (t.mulRight v).value φ = extendedMul (t.value φ) (some (φ v : D)) := by
  let _ := extendedRationalSemiring φ
  exact eval_mulRight v t

theorem value_eq_of_equiv {t t' : RationalTerm U} (h : Equiv t t') : t.value φ = t'.value φ := by
  let _ := extendedRationalSemiring φ
  exact eval_eq_of_equiv h

end RationalTerm

namespace RationalMonomial

theorem value_unit (u : U) : (unit u).value φ = some (φ u : D) :=
  rfl

theorem value_atom (f : RationalTerm U) (m : RationalMonomial U) :
    (atom f m).value φ = extendedMul (extendedInv (f.value φ)) (m.value φ) :=
  rfl

end RationalMonomial

end

end B0192
