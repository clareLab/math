module

public import B0082.Polynomial.Truncated
public import B0082.Group.Transvection
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

namespace B0082

open scoped Polynomial
open Matrix

section Unipotent

variable {R S : Type*} [CommRing R] [CommRing S]

theorem transvection_map (f : R →+* S) (i j : Fin 2) (a : R) :
    (transvection i j a).map f = transvection i j (f a) := by
  ext i' j'
  simp only [transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, single_apply]
  split_ifs <;> simp

noncomputable def upper (a : R) : GL (Fin 2) R :=
  ⟨transvection 0 1 a, transvection 0 1 (-a),
    by rw [transvection_mul_transvection_same _ _ (by decide)]; simp,
    by rw [transvection_mul_transvection_same _ _ (by decide)]; simp⟩

noncomputable def lower (a : R) : GL (Fin 2) R :=
  ⟨transvection 1 0 a, transvection 1 0 (-a),
    by rw [transvection_mul_transvection_same _ _ (by decide)]; simp,
    by rw [transvection_mul_transvection_same _ _ (by decide)]; simp⟩

theorem upper_mul (a b : R) : upper a * upper b = upper (a + b) :=
  Units.ext (transvection_mul_transvection_same _ _ (by decide) a b)

theorem lower_mul (a b : R) : lower a * lower b = lower (a + b) :=
  Units.ext (transvection_mul_transvection_same _ _ (by decide) a b)

theorem upper_zero : upper (0 : R) = 1 :=
  Units.ext (by simp [upper])

theorem lower_zero : lower (0 : R) = 1 :=
  Units.ext (by simp [lower])

theorem upper_map (f : R →+* S) (a : R) :
    f.mapMatrix (upper a : Matrix (Fin 2) (Fin 2) R) = (upper (f a) : Matrix (Fin 2) (Fin 2) S) :=
  transvection_map f 0 1 a

theorem lower_map (f : R →+* S) (a : R) :
    f.mapMatrix (lower a : Matrix (Fin 2) (Fin 2) R) = (lower (f a) : Matrix (Fin 2) (Fin 2) S) :=
  transvection_map f 1 0 a

variable {m : ℕ}

noncomputable def upperAt (h : ℕ) (a : R) : GL (Fin 2) (Truncated R m) :=
  upper (Truncated.const (a ^ h) * Truncated.var R m)

noncomputable def lowerAt (a : R) : GL (Fin 2) (Truncated R m) :=
  lower (Truncated.const a * Truncated.var R m)

theorem upperAt_mul {h : ℕ} {a b : R} (hab : (a + b) ^ h = a ^ h + b ^ h) :
    (upperAt h a * upperAt h b : GL (Fin 2) (Truncated R m)) = upperAt h (a + b) := by
  rw [upperAt, upperAt, upperAt, upper_mul, hab, Truncated.const_add, add_mul]

theorem lowerAt_mul (a b : R) :
    (lowerAt a * lowerAt b : GL (Fin 2) (Truncated R m)) = lowerAt (a + b) := by
  rw [lowerAt, lowerAt, lowerAt, lower_mul, Truncated.const_add, add_mul]

theorem upperAt_zero {h : ℕ} (hh : 0 < h) :
    (upperAt h (0 : R) : GL (Fin 2) (Truncated R m)) = 1 := by
  rw [upperAt, zero_pow hh.ne', Truncated.const_zero, zero_mul, upper_zero]

theorem lowerAt_zero : (lowerAt (0 : R) : GL (Fin 2) (Truncated R m)) = 1 := by
  rw [lowerAt, Truncated.const_zero, zero_mul, lower_zero]

theorem upperAt_map (f : R →+* S) (h : ℕ) (a : R) :
    (Truncated.map f).mapMatrix ((upperAt h a : GL (Fin 2) (Truncated R m)) :
      Matrix (Fin 2) (Fin 2) (Truncated R m)) =
      ((upperAt h (f a) : GL (Fin 2) (Truncated S m)) :
        Matrix (Fin 2) (Fin 2) (Truncated S m)) := by
  rw [upperAt, upper_map, map_mul, Truncated.map_const, Truncated.map_var, map_pow, upperAt]

theorem lowerAt_map (f : R →+* S) (a : R) :
    (Truncated.map f).mapMatrix ((lowerAt a : GL (Fin 2) (Truncated R m)) :
      Matrix (Fin 2) (Fin 2) (Truncated R m)) =
      ((lowerAt (f a) : GL (Fin 2) (Truncated S m)) : Matrix (Fin 2) (Fin 2) (Truncated S m)) := by
  rw [lowerAt, lower_map, map_mul, Truncated.map_const, Truncated.map_var, lowerAt]

theorem upperAt_eq_map {K : Type*} [Field K] (h : ℕ) (a : K) :
    ((upperAt h a : GL (Fin 2) (Truncated K m)) : Matrix (Fin 2) (Fin 2) (Truncated K m)) =
      (Truncated.mk K m).mapMatrix (factor true (a ^ h) : Matrix (Fin 2) (Fin 2) K[X]) := by
  rw [factor, RingHom.mapMatrix_apply, transvection_map, map_mul]
  rfl

theorem lowerAt_eq_map {K : Type*} [Field K] (a : K) :
    ((lowerAt a : GL (Fin 2) (Truncated K m)) : Matrix (Fin 2) (Fin 2) (Truncated K m)) =
      (Truncated.mk K m).mapMatrix (factor false a : Matrix (Fin 2) (Fin 2) K[X]) := by
  rw [factor, RingHom.mapMatrix_apply, transvection_map, map_mul]
  rfl

end Unipotent

section Coefficients

variable {F : Type*} [Field F] {m : ℕ}

noncomputable def coeffMatrix (k : ℕ) (A : Matrix (Fin 2) (Fin 2) (Truncated F m)) :
    Matrix (Fin 2) (Fin 2) F :=
  A.map (Truncated.coeff k)

theorem coeffMatrix_zero_mul (hm : 0 < m) (A B : Matrix (Fin 2) (Fin 2) (Truncated F m)) :
    coeffMatrix 0 (A * B) = coeffMatrix 0 A * coeffMatrix 0 B := by
  ext i j
  simp only [coeffMatrix, Matrix.map_apply, Matrix.mul_apply, Truncated.coeff_sum,
    Truncated.coeff_zero_mul hm]

theorem coeffMatrix_one_mul (hm : 1 < m) (A B : Matrix (Fin 2) (Fin 2) (Truncated F m)) :
    coeffMatrix 1 (A * B) =
      coeffMatrix 0 A * coeffMatrix 1 B + coeffMatrix 1 A * coeffMatrix 0 B := by
  ext i j
  simp only [coeffMatrix, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
    Truncated.coeff_sum, Truncated.coeff_one_mul hm, Finset.sum_add_distrib]

theorem coeffMatrix_zero_one (hm : 0 < m) :
    coeffMatrix 0 (1 : Matrix (Fin 2) (Fin 2) (Truncated F m)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [coeffMatrix, Truncated.coeff_one, hm]
  · simp [coeffMatrix, one_apply_ne hij, Truncated.coeff_zero]

theorem coeffMatrix_one_one :
    coeffMatrix 1 (1 : Matrix (Fin 2) (Fin 2) (Truncated F m)) = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [coeffMatrix, Truncated.coeff_one]
  · simp [coeffMatrix, one_apply_ne hij, Truncated.coeff_zero]

theorem coeff_const_mul_var (hm : 1 < m) (a : F) (k : ℕ) :
    Truncated.coeff k (Truncated.const a * Truncated.var F m) = if k = 1 then a else 0 := by
  rw [Truncated.coeff_const_mul]
  rcases k with _ | k
  · have := Truncated.coeff_zero_var_mul (R := F) (m := m) 1
    rw [mul_one] at this
    simp [this]
  · have := Truncated.coeff_var_mul (R := F) (m := m) k 1
    rw [mul_one] at this
    rw [this, Truncated.coeff_one]
    rcases k with _ | k
    · simp [hm, (by omega : 0 < m)]
    · simp

theorem coeffMatrix_upper (hm : 1 < m) (a : F) :
    coeffMatrix 0 (upper (Truncated.const a * Truncated.var F m) :
      Matrix (Fin 2) (Fin 2) (Truncated F m)) = 1 ∧
    coeffMatrix 1 (upper (Truncated.const a * Truncated.var F m) :
      Matrix (Fin 2) (Fin 2) (Truncated F m)) = Matrix.single 0 1 a := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coeffMatrix, upper, transvection, coeff_const_mul_var hm, Truncated.coeff_one,
        Truncated.coeff_zero, (by omega : 0 < m)]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coeffMatrix, upper, transvection, coeff_const_mul_var hm, Truncated.coeff_one,
        Truncated.coeff_zero]

theorem coeffMatrix_lower (hm : 1 < m) (a : F) :
    coeffMatrix 0 (lower (Truncated.const a * Truncated.var F m) :
      Matrix (Fin 2) (Fin 2) (Truncated F m)) = 1 ∧
    coeffMatrix 1 (lower (Truncated.const a * Truncated.var F m) :
      Matrix (Fin 2) (Fin 2) (Truncated F m)) = Matrix.single 1 0 a := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coeffMatrix, lower, transvection, coeff_const_mul_var hm, Truncated.coeff_one,
        Truncated.coeff_zero, (by omega : 0 < m)]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coeffMatrix, lower, transvection, coeff_const_mul_var hm, Truncated.coeff_one,
        Truncated.coeff_zero]

end Coefficients

section Congruence

variable (F : Type*) [Field F] (m : ℕ) [hm : Fact (1 < m)]

def congruenceSubgroup : Subgroup (GL (Fin 2) (Truncated F m)) where
  carrier := {g | coeffMatrix 0 (g : Matrix (Fin 2) (Fin 2) (Truncated F m)) = 1 ∧
    coeffMatrix 1 (g : Matrix (Fin 2) (Fin 2) (Truncated F m)) 0 0 = 0 ∧
    coeffMatrix 1 (g : Matrix (Fin 2) (Fin 2) (Truncated F m)) 1 1 = 0}
  mul_mem' {g g'} hg hg' := by
    have h0 := coeffMatrix_zero_mul (F := F) (m := m) (by have := hm.out; omega)
      (g : Matrix (Fin 2) (Fin 2) (Truncated F m)) (g' : Matrix (Fin 2) (Fin 2) (Truncated F m))
    have h1 := coeffMatrix_one_mul (F := F) (m := m) hm.out
      (g : Matrix (Fin 2) (Fin 2) (Truncated F m))
      (g' : Matrix (Fin 2) (Fin 2) (Truncated F m))
    simp only [Set.mem_ofPred_eq, Units.val_mul] at hg hg' ⊢
    rw [h0, h1, hg.1, hg'.1]
    refine ⟨one_mul 1, ?_, ?_⟩ <;> simp [hg.2.1, hg.2.2, hg'.2.1, hg'.2.2]
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one,
      coeffMatrix_zero_one (F := F) (m := m) (by have := hm.out; omega),
      coeffMatrix_one_one]
    simp
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have hgi := g.mul_inv
    have h0 := congrArg (coeffMatrix 0) hgi
    have h1 := congrArg (coeffMatrix 1) hgi
    rw [coeffMatrix_zero_mul (F := F) (m := m) (by have := hm.out; omega), hg.1, one_mul,
      coeffMatrix_zero_one (F := F) (m := m) (by have := hm.out; omega)] at h0
    rw [coeffMatrix_one_mul hm.out, hg.1, h0, one_mul, mul_one, coeffMatrix_one_one] at h1
    refine ⟨h0, ?_, ?_⟩
    · have := congrFun (congrFun h1 0) 0
      simp only [Matrix.add_apply, Matrix.zero_apply, hg.2.1, add_zero] at this
      exact this
    · have := congrFun (congrFun h1 1) 1
      simp only [Matrix.add_apply, Matrix.zero_apply, hg.2.2, add_zero] at this
      exact this

abbrev CongruenceElement := congruenceSubgroup F m

variable {F m}

theorem coeffMatrix_zero_element (g : CongruenceElement F m) :
    coeffMatrix 0 ((g : GL (Fin 2) (Truncated F m)) : Matrix (Fin 2) (Fin 2) (Truncated F m)) =
      1 :=
  g.2.1

theorem coeffMatrix_one_element_mul (g g' : CongruenceElement F m) :
    coeffMatrix 1 (((g * g' : CongruenceElement F m) : GL (Fin 2) (Truncated F m)) :
      Matrix (Fin 2) (Fin 2) (Truncated F m)) =
      coeffMatrix 1 ((g : GL (Fin 2) (Truncated F m)) : Matrix (Fin 2) (Fin 2) (Truncated F m)) +
      coeffMatrix 1 ((g' : GL (Fin 2) (Truncated F m)) :
        Matrix (Fin 2) (Fin 2) (Truncated F m)) := by
  rw [Subgroup.coe_mul, Units.val_mul, coeffMatrix_one_mul hm.out, coeffMatrix_zero_element,
    coeffMatrix_zero_element, one_mul, mul_one, add_comm]

end Congruence

end B0082
