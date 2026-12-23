module

public import B0069.Statements.Main
public import B0056.Gowers.Cube
public import Mathlib.Algebra.Group.Pi.Hom

@[expose] public section

namespace B0069

open Finset B0056
open scoped BigOperators

variable {X : Type*} [AddCommGroup X] {d : ℕ}

theorem IsPolynomialOfDegreeAtMost.zero (d : ℕ) :
    IsPolynomialOfDegreeAtMost d (fun _ : X => 0) := by
  intro x h
  simp

theorem IsPolynomialOfDegreeAtMost.add {P Q : X → UnitAddCircle}
    (hP : IsPolynomialOfDegreeAtMost d P) (hQ : IsPolynomialOfDegreeAtMost d Q) :
    IsPolynomialOfDegreeAtMost d (fun x => P x + Q x) := by
  intro x h
  simp only [smul_add, Finset.sum_add_distrib]
  rw [hP x h, hQ x h, add_zero]

theorem IsPolynomialOfDegreeAtMost.zsmul (k : ℤ) {P : X → UnitAddCircle}
    (hP : IsPolynomialOfDegreeAtMost d P) :
    IsPolynomialOfDegreeAtMost d (fun x => k • P x) := by
  intro x h
  have h1 := congrArg (fun t : UnitAddCircle => k • t) (hP x h)
  simp only [Finset.smul_sum, smul_zero] at h1
  refine Eq.trans (Finset.sum_congr rfl fun ω _ => ?_) h1
  exact smul_comm _ _ _

theorem IsPolynomialOfDegreeAtMost.comp_add_right (t : X) {P : X → UnitAddCircle}
    (hP : IsPolynomialOfDegreeAtMost d P) :
    IsPolynomialOfDegreeAtMost d (fun x => P (x + t)) := by
  intro x h
  have e : ∀ y : X, x + y + t = x + t + y := fun y => add_right_comm x y t
  simp only [e]
  exact hP (x + t) h

theorem IsPolynomialOfDegreeAtMost.sum {ι : Type*} (S : Finset ι) {P : ι → X → UnitAddCircle}
    (hP : ∀ j ∈ S, IsPolynomialOfDegreeAtMost d (P j)) :
    IsPolynomialOfDegreeAtMost d (fun x => ∑ j ∈ S, P j x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsPolynomialOfDegreeAtMost.zero d
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hP j (mem_insert_self j S)).add (ih fun i hi => hP i (mem_insert_of_mem hi))

theorem IsPolynomialOfDegreeAtMost.comp_addMonoidHom {Y : Type*} [AddCommGroup Y] (φ : Y →+ X)
    {P : X → UnitAddCircle} (hP : IsPolynomialOfDegreeAtMost d P) :
    IsPolynomialOfDegreeAtMost d (fun y => P (φ y)) := by
  intro y h
  have e : ∀ ω : Fin (d + 1) → Bool,
      φ (y + ∑ i, if ω i then h i else 0) = φ y + ∑ i, if ω i then φ (h i) else 0 := by
    intro ω
    simp only [map_add, map_sum, apply_ite φ, map_zero]
  simp only [e]
  exact hP (φ y) (fun i => φ (h i))

theorem isPolynomialOfDegreeAtMost_sum_apply {n : ℕ} {A : Fin n → Type*}
    [∀ i, AddCommGroup (A i)] {Q : ∀ i, A i → UnitAddCircle}
    (hQ : ∀ i, IsPolynomialOfDegreeAtMost d (Q i)) :
    IsPolynomialOfDegreeAtMost d (fun x : ∀ i, A i => ∑ i, Q i (x i)) :=
  IsPolynomialOfDegreeAtMost.sum univ fun i _ =>
    (hQ i).comp_addMonoidHom (Pi.evalAddMonoidHom A i)

theorem conjPow_toCircle_neg (k : ℕ) (t : UnitAddCircle) :
    conjPow k (AddCircle.toCircle (-t) : ℂ) = AddCircle.toCircle (-((-1 : ℤ) ^ k • t)) := by
  induction k with
  | zero => rw [conjPow_zero, pow_zero, one_smul]
  | succ k ih =>
    rw [conjPow_succ, ih, ← Circle.coe_inv_eq_conj, ← AddCircle.toCircle_neg, pow_succ,
      mul_neg_one, neg_smul, neg_neg]

theorem prod_toCircle_neg {ι : Type*} (S : Finset ι) (t : ι → UnitAddCircle) :
    ∏ j ∈ S, (AddCircle.toCircle (-t j) : ℂ) = AddCircle.toCircle (-∑ j ∈ S, t j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, neg_zero, AddCircle.toCircle_zero, Circle.coe_one]
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, neg_add, AddCircle.toCircle_add,
      Circle.coe_mul]

end B0069
