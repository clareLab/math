module

public import B0198.Statements.Main
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField Polynomial
open scoped Classical

section Twists

variable {F : Type} [Field F] [CharZero F]

theorem discriminant_quadraticTwist (E : WeierstrassCurve F) (a : SquareClass F) :
    (quadraticTwist E a).Δ = (Quotient.out a).val ^ 6 * E.Δ := by
  simp only [quadraticTwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem isElliptic_quadraticTwist (E : WeierstrassCurve F) [E.IsElliptic] (a : SquareClass F) :
    (quadraticTwist E a).IsElliptic :=
  ⟨by
    rw [discriminant_quadraticTwist]
    exact ((Units.isUnit (Quotient.out a)).pow 6).mul WeierstrassCurve.IsElliptic.isUnit⟩

end Twists

section TwoDivision

variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L] (C : WeierstrassCurve K)

def twoDivisionPolynomial : Polynomial L :=
  Polynomial.C 4 * X ^ 3 + Polynomial.C (C.baseChange L).b₂ * X ^ 2 +
    Polynomial.C (2 * (C.baseChange L).b₄) * X + Polynomial.C (C.baseChange L).b₆

theorem twoDivisionPolynomial_ne_zero [CharZero L] : twoDivisionPolynomial L C ≠ 0 := by
  intro h
  have h4 : (4 : L) ≠ 0 := by norm_num
  have : (twoDivisionPolynomial L C).leadingCoeff = 4 := leadingCoeff_cubic h4
  rw [h, leadingCoeff_zero] at this
  exact h4 this.symm

theorem twoDivision_coordinates [CharZero L] {x y : L}
    (h : (C.baseChange L).toAffine.Nonsingular x y)
    (h2 : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h : geometricPoints L C) = 0) :
    (twoDivisionPolynomial L C).IsRoot x ∧
      y = -((C.baseChange L).a₁ * x + (C.baseChange L).a₃) / 2 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.Point.some.injEq] at h2
  have hy : 2 * y + (C.baseChange L).a₁ * x + (C.baseChange L).a₃ = 0 := by
    have := h2.2
    rw [WeierstrassCurve.Affine.negY] at this
    linear_combination this
  have heq := (WeierstrassCurve.Affine.equation_iff' x y).mp h.1
  refine ⟨?_, ?_⟩
  · simp only [twoDivisionPolynomial, Polynomial.IsRoot, eval_add, eval_mul, eval_C, eval_pow,
      eval_X, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination (-4) * heq + (2 * y + (C.baseChange L).a₁ * x + (C.baseChange L).a₃) * hy
  · field_simp
    linear_combination hy

theorem twoDivision_finite [CharZero L] :
    {t : L | ∃ (x y : L) (h : (C.baseChange L).toAffine.Nonsingular x y),
      (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h : geometricPoints L C) = 0 ∧
        (t = x ∨ t = y)}.Finite := by
  let R : Set L := ((twoDivisionPolynomial L C).roots.toFinset : Set L)
  have hR : R.Finite := Finset.finite_toSet _
  refine (hR.union (hR.image fun x => -((C.baseChange L).a₁ * x + (C.baseChange L).a₃) / 2)).subset
    ?_
  rintro t ⟨x, y, h, h2, ht⟩
  obtain ⟨hx, hy⟩ := twoDivision_coordinates L C h h2
  have hxR : x ∈ R := by
    simp only [R, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (twoDivisionPolynomial_ne_zero L C)]
    exact hx
  rcases ht with rfl | rfl
  · exact Or.inl hxR
  · exact Or.inr ⟨x, hxR, hy.symm⟩

theorem finiteDimensional_twoDivisionField [CharZero L] [Algebra.IsAlgebraic K L] :
    FiniteDimensional K (twoDivisionField L C) := by
  have := (twoDivision_finite L C).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

theorem numberField_twoDivisionField [NumberField K] [CharZero L] [Algebra.IsAlgebraic K L] :
    NumberField (twoDivisionField L C) := by
  have := finiteDimensional_twoDivisionField L C
  exact NumberField.of_module_finite K _

end TwoDivision

section Parity

variable {F : Type} [Field F] [NumberField F]

theorem rank_parity (w : RootNumbers) (hS : ShaFinite) (hP : PointParity w)
    (C : WeierstrassCurve F) [C.IsElliptic] : (-1 : ℤ) ^ rank C = w.global F C := by
  let L := AlgebraicClosure F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : Algebra.IsAlgebraic F L := IsAlgClosure.isAlgebraic
  have := numberField_twoDivisionField L C
  have : IsAlgClosure (twoDivisionField L C) L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) _⟩
  have hfin := hS F (twoDivisionField L C) L C
  exact hP F L C inferInstance inferInstance

end Parity

end B0198.Twists
