module

public import B0192.Descent.Projection
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace B0192.CrossedProduct

universe u

open Matrix

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {N : Subgroup G} [N.Normal] [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)]
  {s : G ⧸ N → G} (hs : ∀ a, (s a : G ⧸ N) = a)

include hs

omit [Fintype (G ⧸ N)] in
theorem projection_mul_unit (a : G ⧸ N) (g : G) (c : K) :
    (X.projection N ((X.unit (s a) : X.R) * (X.coeff c * X.unit g)) : X.R) =
      if a * (g : G ⧸ N) = 1 then (X.unit (s a) : X.R) * (X.coeff c * X.unit g) else 0 := by
  obtain ⟨b, hb⟩ := X.exists_term_mul_term 1 c (s a) g
  rw [map_one, one_mul] at hb
  have he : s a * g ∈ N ↔ a * (g : G ⧸ N) = 1 := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hs]
  rw [hb, X.projection_term]
  simp only [he]

theorem sum_projection (x : X.R) :
    ∑ a, (((X.unit (s a))⁻¹ : X.Rˣ) : X.R) *
      (X.projection N ((X.unit (s a) : X.R) * x) : X.R) = x := by
  obtain ⟨f, rfl⟩ := X.bijective.2 x
  dsimp only
  simp only [Finsupp.sum, Finset.mul_sum, map_sum, ← Subring.subtype_apply]
  simp only [Subring.subtype_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (g : G ⧸ N)⁻¹]
  · simp [projection_mul_unit X hs]
  · intro a _ ha
    have hh : a * (g : G ⧸ N) ≠ 1 := fun h => ha (eq_inv_of_mul_eq_one_left h)
    simp [projection_mul_unit X hs, hh]
  · simp

theorem projection_product (x y : X.R) :
    X.projection N (x * y) =
      ∑ a, X.projection N (x * ((X.unit (s a))⁻¹ : X.Rˣ)) *
        X.projection N ((X.unit (s a) : X.R) * y) := by
  conv_lhs => rw [← X.sum_projection hs y, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, X.projection_mul]

omit [Fintype (G ⧸ N)] in
theorem projection_unit_inv (a b : G ⧸ N) :
    X.projection N ((X.unit (s a) : X.R) * ((X.unit (s b))⁻¹ : X.Rˣ)) =
      if a = b then 1 else 0 := by
  by_cases h : a = b
  · rw [h, ite_eq_left rfl, Units.mul_inv]
    exact X.projection_sub N 1
  obtain ⟨c, hc⟩ := X.exists_unit_inv (s b)
  rw [hc, ite_eq_right h]
  apply Subtype.ext
  rw [X.projection_mul_unit hs, QuotientGroup.mk_inv, hs, ite_eq_right (mt mul_inv_eq_one.mp h)]
  rfl

noncomputable def regularRepresentation (hs : ∀ a, (s a : G ⧸ N) = a) :
    X.R →+* Matrix (G ⧸ N) (G ⧸ N) (X.sub N) where
  toFun x := of fun a b => X.projection N
    ((X.unit (s a) : X.R) * x * ((X.unit (s b))⁻¹ : X.Rˣ))
  map_zero' := by ext a b; simp
  map_add' x y := by ext a b; simp [mul_add, add_mul]
  map_one' := by ext a b; simp [X.projection_unit_inv hs, Matrix.one_apply]
  map_mul' x y := by
    ext a b
    simp only [Matrix.mul_apply, of_apply]
    rw [← mul_assoc, mul_assoc _ y, X.projection_product hs]
    simp only [mul_assoc]

end B0192.CrossedProduct
