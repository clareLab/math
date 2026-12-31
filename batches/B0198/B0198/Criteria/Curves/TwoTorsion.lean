module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

@[expose] public section

noncomputable section

namespace B0198.Criteria

open WeierstrassCurve.Affine
open scoped Classical

section CubicRoots

variable {L : Type*} [Field L]

structure HasCubicRoots (W : WeierstrassCurve L) (r₀ r₁ r₂ : L) : Prop where
  a₁ : W.a₁ = 0
  a₃ : W.a₃ = 0
  a₂ : W.a₂ = -(r₀ + r₁ + r₂)
  a₄ : W.a₄ = r₀ * r₁ + r₀ * r₂ + r₁ * r₂
  a₆ : W.a₆ = -(r₀ * r₁ * r₂)

variable {W : WeierstrassCurve L} {r₀ r₁ r₂ : L}

theorem HasCubicRoots.swap (h : HasCubicRoots W r₀ r₁ r₂) : HasCubicRoots W r₁ r₀ r₂ :=
  ⟨h.a₁, h.a₃, by rw [h.a₂]; ring, by rw [h.a₄]; ring, by rw [h.a₆]; ring⟩

theorem HasCubicRoots.rotate (h : HasCubicRoots W r₀ r₁ r₂) : HasCubicRoots W r₂ r₀ r₁ :=
  ⟨h.a₁, h.a₃, by rw [h.a₂]; ring, by rw [h.a₄]; ring, by rw [h.a₆]; ring⟩

theorem HasCubicRoots.nonsingular (h : HasCubicRoots W r₀ r₁ r₂) (h₁ : r₀ ≠ r₁) (h₂ : r₀ ≠ r₂) :
    W.toAffine.Nonsingular r₀ 0 := by
  rw [nonsingular_iff, equation_iff, h.a₁, h.a₂, h.a₃, h.a₄, h.a₆]
  refine ⟨by ring, Or.inl fun e => ?_⟩
  have e' : (r₀ - r₁) * (r₀ - r₂) = 0 := by linear_combination -e
  rcases mul_eq_zero.mp e' with e'' | e''
  · exact h₁ (sub_eq_zero.mp e'')
  · exact h₂ (sub_eq_zero.mp e'')

theorem nonsingular_quarter (h : HasCubicRoots W r₀ r₁ r₂) {α β : L}
    (h₁ : r₁ = r₀ - α ^ 2) (h₂ : r₂ = r₀ - β ^ 2) (h2 : (2 : L) ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαβ : α + β ≠ 0) : W.toAffine.Nonsingular (r₀ + α * β) (α * β * (α + β)) := by
  subst h₁ h₂
  rw [nonsingular_iff, equation_iff, h.a₁, h.a₂, h.a₃, h.a₄, h.a₆]
  refine ⟨by ring, Or.inr fun e => ?_⟩
  have e' : 2 * (α * β * (α + β)) = 0 := by linear_combination e
  simp only [mul_eq_zero] at e'
  tauto

theorem two_smul_quarter (h : HasCubicRoots W r₀ r₁ r₂) {α β : L}
    (h₁ : r₁ = r₀ - α ^ 2) (h₂ : r₂ = r₀ - β ^ 2) (h2 : (2 : L) ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαβ : α + β ≠ 0) (hQ : W.toAffine.Nonsingular (r₀ + α * β) (α * β * (α + β)))
    (hT : W.toAffine.Nonsingular r₀ 0) :
    2 • (Point.some _ _ hQ : W.toAffine.Point) = Point.some _ _ hT := by
  have hy0 : α * β * (α + β) ≠ 0 := mul_ne_zero (mul_ne_zero hα hβ) hαβ
  have hy : α * β * (α + β) ≠ W.toAffine.negY (r₀ + α * β) (α * β * (α + β)) := by
    rw [negY, h.a₁, h.a₃]
    intro e
    apply hy0
    have e' : 2 * (α * β * (α + β)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp e').resolve_left h2
  have hden : α * β * (α + β) - W.toAffine.negY (r₀ + α * β) (α * β * (α + β)) ≠ 0 :=
    sub_ne_zero.mpr hy
  have hℓ : W.toAffine.slope (r₀ + α * β) (r₀ + α * β) (α * β * (α + β)) (α * β * (α + β)) =
      α + β := by
    rw [slope_of_Y_ne rfl hy, div_eq_iff hden, negY, h.a₁, h.a₂, h.a₃, h.a₄, h₁, h₂]
    ring
  rw [two_nsmul, Point.add_self_of_Y_ne hy, Point.some.injEq]
  simp only [addX, addY, negAddY, negY, hℓ, h.a₁, h.a₂, h.a₃, h₁, h₂]
  constructor <;> ring

theorem quarter_neg_eq_add (h : HasCubicRoots W r₀ r₁ r₂) {α β : L}
    (h₁ : r₁ = r₀ - α ^ 2) (h₂ : r₂ = r₀ - β ^ 2) (hα : α ≠ 0) (hαβ : α + β ≠ 0)
    (hQ : W.toAffine.Nonsingular (r₀ + α * β) (α * β * (α + β)))
    (hQ' : W.toAffine.Nonsingular (r₀ + α * -β) (α * -β * (α + -β)))
    (hT : W.toAffine.Nonsingular r₁ 0) :
    (Point.some _ _ hQ' : W.toAffine.Point) = Point.some _ _ hQ + Point.some _ _ hT := by
  have hx : r₀ + α * β ≠ r₁ := by
    rw [h₁]
    intro e
    apply mul_ne_zero hα hαβ
    linear_combination e
  have hden : r₀ + α * β - r₁ ≠ 0 := sub_ne_zero.mpr hx
  have hℓ : W.toAffine.slope (r₀ + α * β) r₁ (α * β * (α + β)) 0 = β := by
    rw [slope_of_X_ne hx, div_eq_iff hden, h₁]
    ring
  rw [Point.add_of_X_ne hx, Point.some.injEq, hℓ]
  simp only [addX, addY, negAddY, negY, h.a₁, h.a₂, h.a₃, h₁, h₂]
  constructor <;> ring

theorem root_add_root (h : HasCubicRoots W r₀ r₁ r₂) (h₀₁ : r₀ ≠ r₁)
    (hT₀ : W.toAffine.Nonsingular r₀ 0) (hT₁ : W.toAffine.Nonsingular r₁ 0)
    (hT₂ : W.toAffine.Nonsingular r₂ 0) :
    (Point.some _ _ hT₀ : W.toAffine.Point) + Point.some _ _ hT₁ = Point.some _ _ hT₂ := by
  have hℓ : W.toAffine.slope r₀ r₁ 0 0 = 0 := by
    rw [slope_of_X_ne h₀₁]
    simp
  rw [Point.add_of_X_ne h₀₁, Point.some.injEq]
  simp only [addX, addY, negAddY, negY, hℓ, h.a₁, h.a₂, h.a₃]
  constructor <;> ring

theorem two_smul_root (h : HasCubicRoots W r₀ r₁ r₂) {x : L} (hT : W.toAffine.Nonsingular x 0) :
    2 • (Point.some _ _ hT : W.toAffine.Point) = 0 := by
  rw [two_nsmul]
  exact Point.add_self_of_Y_eq (by rw [negY, h.a₁, h.a₃]; ring)

theorem eq_root_of_two_smul (h : HasCubicRoots W r₀ r₁ r₂) (h2 : (2 : L) ≠ 0)
    (P : W.toAffine.Point) (hP : 2 • P = 0) :
    P = 0 ∨ ∃ (x : L) (hx : W.toAffine.Nonsingular x 0), P = Point.some _ _ hx ∧
      (x = r₀ ∨ x = r₁ ∨ x = r₂) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Or.inl rfl
  · right
    rw [two_nsmul] at hP
    have hP' := eq_neg_of_add_eq_zero_left hP
    rw [Point.neg_some, Point.some.injEq] at hP'
    have hy : y = 0 := by
      have e := hP'.2
      rw [negY, h.a₁, h.a₃] at e
      have e' : 2 * y = 0 := by linear_combination e
      exact (mul_eq_zero.mp e').resolve_left h2
    subst hy
    refine ⟨x, hxy, rfl, ?_⟩
    have e := hxy.1
    rw [equation_iff, h.a₁, h.a₂, h.a₃, h.a₄, h.a₆] at e
    have e' : (x - r₀) * (x - r₁) * (x - r₂) = 0 := by linear_combination -e
    rcases mul_eq_zero.mp e' with e'' | e''
    · rcases mul_eq_zero.mp e'' with e''' | e'''
      · exact Or.inl (sub_eq_zero.mp e''')
      · exact Or.inr (Or.inl (sub_eq_zero.mp e'''))
    · exact Or.inr (Or.inr (sub_eq_zero.mp e''))

end CubicRoots

end B0198.Criteria
