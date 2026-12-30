module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.LSum

@[expose] public section

namespace B0187

noncomputable section

open Finsupp MulOpposite

universe u v

abbrev Operator (A : Type u) [Ring A] : Type u := Module.End Aᵐᵒᵖ (ℤ →₀ A)

instance operatorRing (A : Type u) [Ring A] : Ring (Operator A) :=
  inferInstanceAs (Ring (Module.End Aᵐᵒᵖ (ℤ →₀ A)))

variable {A : Type u} [Ring A]

theorem op_smul_single (a b : A) (y : ℤ) : op b • single y a = single y (a * b) := by
  rw [smul_single, op_smul_eq_mul]

theorem Operator.apply_single (F : Operator A) (y : ℤ) (a : A) :
    F (single y a) = op a • F (single y 1) := by
  rw [← map_smul, op_smul_single, one_mul]

theorem Operator.ext_single {F G : Operator A} (h : ∀ y, F (single y 1) = G (single y 1)) :
    F = G :=
  lhom_ext fun y a => by rw [F.apply_single, G.apply_single, h]

theorem Operator.eq_zero_of_single {F : Operator A} (h : ∀ y, F (single y 1) = 0) : F = 0 :=
  Operator.ext_single fun y => by rw [h, LinearMap.zero_apply]

def weightedShift (d : ℤ → ℤ) (c : ℤ → A) : Operator A where
  toFun v := v.sum fun y a => single (y + d y) (c y * a)
  map_add' v w := sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [mul_add, single_add]
  map_smul' b v := by
    simp only [RingHom.id_apply]
    rw [sum_smul_index' (fun _ => by simp), smul_sum]
    simp only [smul_single, MulOpposite.smul_eq_mul_unop, mul_assoc]

@[simp]
theorem weightedShift_single (d : ℤ → ℤ) (c : ℤ → A) (y : ℤ) (a : A) :
    weightedShift d c (single y a) = single (y + d y) (c y * a) := by
  simp only [weightedShift, LinearMap.coe_mk, AddHom.coe_mk]
  exact sum_single_index (by simp)

theorem weightedShift_mul (d d' : ℤ → ℤ) (c c' : ℤ → A) :
    weightedShift d c * weightedShift d' c' =
      weightedShift (fun y => d' y + d (y + d' y)) (fun y => c (y + d' y) * c' y) :=
  Operator.ext_single fun y => by simp [mul_apply_eq_comp, add_assoc]

theorem weightedShift_add (d : ℤ → ℤ) (c c' : ℤ → A) :
    weightedShift d (c + c') = weightedShift d c + weightedShift d c' :=
  Operator.ext_single fun y => by simp [single_add]

theorem weightedShift_zero (d : ℤ → ℤ) : weightedShift d (0 : ℤ → A) = 0 :=
  Operator.ext_single fun y => by simp

def diagonal : (ℤ → A) →+* Operator A where
  toFun c := weightedShift 0 c
  map_one' := Operator.ext_single fun y => by simp [one_apply_eq_self]
  map_mul' c c' := Operator.ext_single fun y => by simp [mul_apply_eq_comp]
  map_zero' := weightedShift_zero 0
  map_add' c c' := weightedShift_add 0 c c'

@[simp]
theorem diagonal_single (c : ℤ → A) (y : ℤ) (a : A) :
    diagonal c (single y a) = single y (c y * a) := by
  simp [diagonal]

def scalar : A →+* Operator A := diagonal.comp (Pi.constRingHom ℤ A)

@[simp]
theorem scalar_single (b : A) (y : ℤ) (a : A) : scalar b (single y a) = single y (b * a) := by
  simp [scalar]

theorem scalar_injective : Function.Injective (scalar : A → Operator A) := by
  intro a b h
  have h₁ := congrArg (fun F : Operator A => F (single 0 1) 0) h
  simpa using h₁

def translation (n : ℤ) : Operator A := weightedShift (fun _ => n) 1

@[simp]
theorem translation_single (n y : ℤ) (a : A) :
    translation n (single y a) = single (y + n) a := by
  simp [translation]

theorem translation_mul (m n : ℤ) :
    (translation m * translation n : Operator A) = translation (m + n) :=
  Operator.ext_single fun y => by simp [mul_apply_eq_comp, add_assoc, add_comm n m]

theorem translation_zero : (translation 0 : Operator A) = 1 :=
  Operator.ext_single fun y => by simp [one_apply_eq_self]

theorem translation_conj (n : ℤ) (c : ℤ → A) :
    translation n * diagonal c * translation (-n) = diagonal fun y => c (y - n) :=
  Operator.ext_single fun y => by simp [mul_apply_eq_comp, sub_eq_add_neg]

theorem translation_mul_scalar (n : ℤ) (b : A) :
    translation n * scalar b = scalar b * translation n :=
  Operator.ext_single fun y => by simp [mul_apply_eq_comp]

theorem diagonal_mul_scalar (c : ℤ → A) (b : A) (h : ∀ y, c y * b = b * c y) :
    diagonal c * scalar b = scalar b * diagonal c :=
  Operator.ext_single fun y => by simp [mul_apply_eq_comp, h]

section Algebra

variable {k : Type v} [CommRing k] [Algebra k A]

instance : SMulCommClass Aᵐᵒᵖ k A := SMulCommClass.symm k Aᵐᵒᵖ A

instance operatorAlgebra : Algebra k (Operator A) := Module.End.instAlgebra k Aᵐᵒᵖ (ℤ →₀ A)

def scalarAlgHom : A →ₐ[k] Operator A :=
  { scalar with
    commutes' := fun c => Operator.ext_single fun y => by
      simp [Algebra.algebraMap_eq_smul_one] }

theorem scalarAlgHom_apply (a : A) : (scalarAlgHom (k := k) a : Operator A) = scalar a := rfl

theorem algebraMap_operator (c : k) :
    algebraMap k (Operator A) c = scalar (algebraMap k A c) :=
  ((scalarAlgHom (k := k)).commutes c).symm

end Algebra

end

end B0187
