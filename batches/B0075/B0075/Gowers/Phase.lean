module

public import B0075.Gowers.Cube
public import B0075.Cube.Degree
public import B0075.Polynomial.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0075

open Finset
open scoped BigOperators ComplexConjugate

theorem norm_toCircle (θ : UnitAddCircle) : ‖(AddCircle.toCircle θ : ℂ)‖ = 1 :=
  Circle.norm_coe _

theorem coe_toCircle_add (θ θ' : UnitAddCircle) :
    (AddCircle.toCircle (θ + θ') : ℂ) = AddCircle.toCircle θ * AddCircle.toCircle θ' := by
  rw [AddCircle.toCircle_add, Circle.coe_mul]

theorem coe_toCircle_neg (θ : UnitAddCircle) :
    (AddCircle.toCircle (-θ) : ℂ) = conj (AddCircle.toCircle θ : ℂ) := by
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

theorem coe_toCircle_zero : (AddCircle.toCircle (0 : UnitAddCircle) : ℂ) = 1 := by
  rw [AddCircle.toCircle_zero, Circle.coe_one]

theorem coe_toCircle_sub (θ θ' : UnitAddCircle) :
    (AddCircle.toCircle (θ - θ') : ℂ) =
      AddCircle.toCircle θ * conj (AddCircle.toCircle θ' : ℂ) := by
  rw [sub_eq_add_neg, coe_toCircle_add, coe_toCircle_neg]

theorem neg_one_pow_sub {s m : ℕ} (h : m ≤ s) : (-1 : ℤ) ^ (s - m) = (-1) ^ s * (-1) ^ m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have h2 : ((-1 : ℤ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [Nat.add_sub_cancel_left, pow_add]
  linear_combination (-((-1 : ℤ) ^ t)) * h2

theorem conjPow_toCircle (n : ℕ) (θ : UnitAddCircle) :
    conjPow n (AddCircle.toCircle θ : ℂ) = AddCircle.toCircle (((-1 : ℤ) ^ n) • θ) := by
  induction n with
  | zero => simp [conjPow_zero]
  | succ n ih =>
    rw [conjPow_succ, ih, ← coe_toCircle_neg, pow_succ, mul_neg_one, neg_smul]

theorem coe_toCircle_sum {ι : Type*} (s : Finset ι) (θ : ι → UnitAddCircle) :
    (AddCircle.toCircle (∑ i ∈ s, θ i) : ℂ) = ∏ i ∈ s, (AddCircle.toCircle (θ i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, coe_toCircle_add, ih]

theorem sum_cube_eq_sum_finset {A : Type*} [AddCommMonoid A] {s : ℕ} (F : Finset (Fin s) → A) :
    ∑ ω : Fin s → Fin 2, F (support ω) = ∑ S : Finset (Fin s), F S :=
  Fintype.sum_bijective support ⟨fun ω ω' h => by
    rw [← indicatorVertex_support ω, h, indicatorVertex_support],
    fun S => ⟨indicatorVertex S, support_indicatorVertex S⟩⟩ _ _ fun _ => rfl

theorem sum_cube_eq_cubeDiff {G A : Type*} [AddCommGroup G] [AddCommGroup A] {s : ℕ} (P : G → A)
    (h : Fin s → G) (x : G) : ∑ ω : Fin s → Fin 2, ((-1 : ℤ) ^ #(support ω)) • P (x + cubeSum ω h) =
      ((-1 : ℤ) ^ s) • cubeDiff P h x := by
  unfold cubeSum
  rw [sum_cube_eq_sum_finset (fun S => ((-1 : ℤ) ^ S.card) • P (x + ∑ i ∈ S, h i)),
    cubeDiff_eq_sum, smul_sum]
  refine sum_congr rfl fun S _ => ?_
  have hS : S.card ≤ s := by simpa using card_le_univ S
  rw [smul_smul, neg_one_pow_sub hS, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

theorem gowersNormPow_mul_conj_toCircle {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ}
    (f : G → ℂ) (P : G → UnitAddCircle) (hP : IsNonclassicalPoly s P) :
    gowersNormPow (s + 1) (fun x => f x * conj (AddCircle.toCircle (P x) : ℂ)) =
      gowersNormPow (s + 1) f := by
  simp only [gowersNormPow, gowersInner]
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun h _ => ?_
  simp only [cubeProduct, conjPow_mul, prod_mul_distrib]
  have h1 : ∏ ω : Fin (s + 1) → Fin 2,
      conjPow #(support ω) (conj (AddCircle.toCircle (P (x + cubeSum ω h)) : ℂ)) = 1 := by
    simp only [← coe_toCircle_neg, conjPow_toCircle, smul_neg]
    rw [← coe_toCircle_sum, sum_neg_distrib, sum_cube_eq_cubeDiff, hP h x, smul_zero, neg_zero,
      coe_toCircle_zero]
  rw [h1, mul_one]
end B0075
