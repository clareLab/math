module

public import B0182.FiniteAverage
public import B0057.ProductDegree
public import B0057.Circle.Distance
public import B0057.Gowers.Average

@[expose] public section

namespace B0182

open Finset B0057 B0057.Statements
open scoped BigOperators

theorem norm_toCircle_sub_sub_one (a b : UnitAddCircle) :
    ‖(AddCircle.toCircle (a - b) : ℂ) - 1‖ =
      ‖(AddCircle.toCircle a : ℂ) - (AddCircle.toCircle b : ℂ)‖ := by
  calc ‖(AddCircle.toCircle (a - b) : ℂ) - 1‖
      = ‖(AddCircle.toCircle b : ℂ)‖ * ‖(AddCircle.toCircle (a - b) : ℂ) - 1‖ := by
        rw [norm_toCircle, one_mul]
    _ = ‖(AddCircle.toCircle b : ℂ) * ((AddCircle.toCircle (a - b) : ℂ) - 1)‖ :=
        (norm_mul _ _).symm
    _ = ‖(AddCircle.toCircle a : ℂ) - (AddCircle.toCircle b : ℂ)‖ := by
        rw [mul_sub, mul_one, ← Circle.coe_mul, ← AddCircle.toCircle_add, add_sub_cancel]

theorem norm_toCircle_sub_le (a b : UnitAddCircle) :
    ‖(AddCircle.toCircle (a - b) : ℂ) - 1‖ ≤
      ‖(AddCircle.toCircle a : ℂ) - 1‖ + ‖(AddCircle.toCircle b : ℂ) - 1‖ := by
  rw [norm_toCircle_sub_sub_one]
  calc ‖(AddCircle.toCircle a : ℂ) - (AddCircle.toCircle b : ℂ)‖
      = ‖((AddCircle.toCircle a : ℂ) - 1) + -((AddCircle.toCircle b : ℂ) - 1)‖ := by
        congr 1
        ring
    _ ≤ ‖(AddCircle.toCircle a : ℂ) - 1‖ + ‖-((AddCircle.toCircle b : ℂ) - 1)‖ :=
        norm_add_le _ _
    _ = _ := by rw [norm_neg]

variable {V : Type*} [AddCommGroup V] [Fintype V]

theorem expect_toCircle_eq_zero (L : V →+ UnitAddCircle) {x₀ : V} (hx₀ : L x₀ ≠ 0) :
    𝔼 x, (AddCircle.toCircle (L x) : ℂ) = 0 := by
  have hshift : 𝔼 x, (AddCircle.toCircle (L (x + x₀)) : ℂ) =
      𝔼 x, (AddCircle.toCircle (L x) : ℂ) :=
    expect_add_right (fun x => (AddCircle.toCircle (L x) : ℂ)) x₀
  have hmul : 𝔼 x, (AddCircle.toCircle (L (x + x₀)) : ℂ) =
      (AddCircle.toCircle (L x₀) : ℂ) * 𝔼 x, (AddCircle.toCircle (L x) : ℂ) := by
    rw [Finset.mul_expect]
    refine expect_congr rfl fun x _ => ?_
    rw [map_add, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
  have hne : (AddCircle.toCircle (L x₀) : ℂ) ≠ 1 := by
    intro h
    apply hx₀
    refine AddCircle.injective_toCircle one_ne_zero (Circle.ext ?_)
    rw [h, AddCircle.toCircle_zero, Circle.coe_one]
  have h2 : ((AddCircle.toCircle (L x₀) : ℂ) - 1) * 𝔼 x, (AddCircle.toCircle (L x) : ℂ) = 0 := by
    rw [sub_mul, one_mul, ← hmul, hshift, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)

theorem eq_of_fwdDiff_eq {P : V → UnitAddCircle} (hd : ∀ v y, P (y + v) - P y = P v - P 0)
    (hsmall : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - 1‖ < 1) (x : V) : P x = P 0 := by
  let L : V →+ UnitAddCircle :=
    { toFun := fun v => P v - P 0
      map_zero' := sub_self _
      map_add' := fun v w => by
        have h := hd v w
        rw [add_comm w v] at h
        show P (v + w) - P 0 = P v - P 0 + (P w - P 0)
        rw [← h]
        abel }
  by_contra hx
  have hL : L x ≠ 0 := sub_ne_zero.2 hx
  have hS := expect_toCircle_eq_zero L hL
  have hP' : ∀ y, (AddCircle.toCircle (P y) : ℂ) =
      (AddCircle.toCircle (P 0) : ℂ) * (AddCircle.toCircle (L y) : ℂ) := fun y => by
    rw [← Circle.coe_mul, ← AddCircle.toCircle_add]
    congr 2
    change P y = P 0 + (P y - P 0)
    abel
  have hE : 𝔼 y, ((AddCircle.toCircle (P y) : ℂ) - 1) = -1 := by
    rw [expect_sub_distrib, Fintype.expect_const, expect_congr rfl fun y _ => hP' y,
      ← Finset.mul_expect, hS, mul_zero, zero_sub]
  have h1 : (1 : ℝ) ≤ 𝔼 y, ‖(AddCircle.toCircle (P y) : ℂ) - 1‖ := by
    calc (1 : ℝ) = ‖𝔼 y, ((AddCircle.toCircle (P y) : ℂ) - 1)‖ := by
          rw [hE, norm_neg, norm_one]
      _ ≤ _ := norm_expect_le
  linarith

theorem eq_of_isNonclassicalPoly_of_expect_lt :
    ∀ (d : ℕ) {P : V → UnitAddCircle}, IsNonclassicalPoly (d + 1) P →
      𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - 1‖ < (1 / 2 : ℝ) ^ d → ∀ x, P x = P 0
  | 0, P, hP, hs => by
    refine eq_of_fwdDiff_eq (fun v y => ?_) (by simpa using hs)
    have h := eq_of_isNonclassicalPoly_zero ((isNonclassicalPoly_succ_iff P).1 hP v) y 0
    simp only [fwdDiff, zero_add] at h
    exact h
  | d + 1, P, hP, hs => by
    refine eq_of_fwdDiff_eq (fun v y => ?_)
      (hs.trans_le (pow_le_one₀ (by norm_num) (by norm_num)))
    have hQ := (isNonclassicalPoly_succ_iff P).1 hP v
    have hsQ : 𝔼 x, ‖(AddCircle.toCircle (fwdDiff v P x) : ℂ) - 1‖ < (1 / 2 : ℝ) ^ d := by
      calc 𝔼 x, ‖(AddCircle.toCircle (fwdDiff v P x) : ℂ) - 1‖
          ≤ 𝔼 x, (‖(AddCircle.toCircle (P (x + v)) : ℂ) - 1‖ +
              ‖(AddCircle.toCircle (P x) : ℂ) - 1‖) :=
            expect_le_expect fun x _ => norm_toCircle_sub_le _ _
        _ = 2 * 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - 1‖ := by
            rw [expect_add_distrib,
              expect_add_right (fun x => ‖(AddCircle.toCircle (P x) : ℂ) - 1‖) v]
            ring
        _ < 2 * (1 / 2 : ℝ) ^ (d + 1) := by linarith
        _ = (1 / 2 : ℝ) ^ d := by rw [pow_succ]; ring
    have h := eq_of_isNonclassicalPoly_of_expect_lt d hQ hsQ y
    simp only [fwdDiff, zero_add] at h
    exact h

end B0182
