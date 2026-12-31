module

public import B0198.Ranks.EllipticCurves
public import B0198.Corollaries
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField WeierstrassCurve.Affine
open scoped Classical

section Rotation

variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve.Affine K) (ι : K)

structure IsRotationCurve : Prop where
  a₁ : W.a₁ = 0
  a₂ : W.a₂ = 0
  a₃ : W.a₃ = 0
  a₆ : W.a₆ = 0
  sq : ι * ι = -1

variable {W ι}

omit [CharZero K] in
theorem rotation_nonsingular (hW : IsRotationCurve W ι) {x y : K} (h : W.Nonsingular x y) :
    W.Nonsingular (-x) (ι * y) := by
  have hι : ι ≠ 0 := fun h0 => by have := hW.sq; rw [h0, zero_mul] at this; simp at this
  rw [nonsingular_iff] at h ⊢
  rw [equation_iff] at h ⊢
  simp only [hW.a₁, hW.a₂, hW.a₃, hW.a₆, zero_mul, mul_zero, add_zero, sub_zero] at h ⊢
  refine ⟨?_, ?_⟩
  · linear_combination (-1 : K) * h.1 + y ^ 2 * hW.sq
  · rcases h.2 with h2 | h2
    · left
      simpa using h2
    · right
      intro h3
      apply h2
      have : ι * (y - -y) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp this with h4 | h4
      · exact absurd h4 hι
      · linear_combination h4

def rotation (hW : IsRotationCurve W ι) : W.Point →+ W.Point where
  toFun
    | 0 => 0
    | Point.some x y h => Point.some (-x) (ι * y) (rotation_nonsingular hW h)
  map_zero' := rfl
  map_add' := by
    have hι : ι ≠ 0 := fun h0 => by have := hW.sq; rw [h0, zero_mul] at this; simp at this
    have hneg : ∀ x y, W.negY x y = -y := fun x y => by
      simp [negY, hW.a₁, hW.a₃]
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.1 hxy.2]
      symm
      refine Point.add_of_Y_eq (by rw [hxy.1]) ?_
      rw [hneg, hxy.2, hneg]
      ring
    · have hxy' : ¬(-x₁ = -x₂ ∧ ι * y₁ = W.negY (-x₂) (ι * y₂)) := by
        rintro ⟨h1, h2⟩
        apply hxy
        refine ⟨neg_injective h1, ?_⟩
        rw [hneg] at h2 ⊢
        have : ι * (y₁ + y₂) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp this with h4 | h4
        · exact absurd h4 hι
        · linear_combination h4
      rw [Point.add_some hxy]
      change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
      rw [Point.add_some hxy']
      have hslope : W.slope (-x₁) (-x₂) (ι * y₁) (ι * y₂) = -ι * W.slope x₁ x₂ y₁ y₂ := by
        by_cases hx : x₁ = x₂
        · have hy : y₁ ≠ W.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
          have hy' : ι * y₁ ≠ W.negY (-x₂) (ι * y₂) := fun hy' => hxy' ⟨by rw [hx], hy'⟩
          rw [slope_of_Y_ne hx hy, slope_of_Y_ne (by rw [hx]) hy', hneg, hneg]
          simp only [hW.a₁, hW.a₂, zero_mul, mul_zero, add_zero, sub_zero]
          by_cases hy0 : y₁ = 0
          · simp [hy0]
          · have h2 : (2 : K) ≠ 0 := two_ne_zero
            field_simp
            linear_combination (3 * x₁ ^ 2 + W.a₄) * hW.sq
        · have hx' : -x₁ ≠ -x₂ := fun h => hx (neg_injective h)
          rw [slope_of_X_ne hx, slope_of_X_ne hx']
          have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
          have : -x₁ - -x₂ ≠ 0 := sub_ne_zero.mpr hx'
          field_simp
          ring
      rw [Point.some.injEq]
      simp only [addY, negAddY, addX, hneg, hslope, hW.a₁, hW.a₂, zero_mul, add_zero,
        sub_zero]
      constructor
      · linear_combination -(W.slope x₁ x₂ y₁ y₂) ^ 2 * hW.sq
      · linear_combination -(W.slope x₁ x₂ y₁ y₂) ^ 3 * ι * hW.sq

theorem rotation_some (hW : IsRotationCurve W ι) {x y : K} (h : W.Nonsingular x y) :
    rotation hW (Point.some x y h) = Point.some (-x) (ι * y) (rotation_nonsingular hW h) := rfl

theorem rotation_rotation (hW : IsRotationCurve W ι) (P : W.Point) :
    rotation hW (rotation hW P) = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [rotation_some, rotation_some, Point.neg_some, Point.some.injEq]
    refine ⟨neg_neg x, ?_⟩
    simp only [negY, hW.a₁, hW.a₃, zero_mul, sub_zero]
    linear_combination y * hW.sq

end Rotation

section Gaussian

abbrev GaussianField := CyclotomicField 4 ℚ

def gaussianCurve : WeierstrassCurve GaussianField := ⟨0, 0, 0, -1, 0⟩

instance : IsCyclotomicExtension {4} ℚ GaussianField := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 4 ℚ

def gaussianUnit : GaussianField := IsCyclotomicExtension.zeta 4 ℚ GaussianField

theorem gaussianUnit_sq : gaussianUnit * gaussianUnit = -1 := by
  have h : IsPrimitiveRoot gaussianUnit 4 := IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField
  have h4 : gaussianUnit ^ 4 = 1 := h.pow_eq_one
  have h2 : gaussianUnit ^ 2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num)
  have : (gaussianUnit ^ 2 - 1) * (gaussianUnit ^ 2 + 1) = 0 := by
    linear_combination h4
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) h2
  · linear_combination h0

instance : gaussianCurve.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  simp only [gaussianCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

theorem rotationCurve_baseChange (K : Type) [Field K] [Algebra GaussianField K] :
    IsRotationCurve (gaussianCurve.baseChange K).toAffine (algebraMap GaussianField K gaussianUnit)
    where
  a₁ := by simp [gaussianCurve]
  a₂ := by simp [gaussianCurve]
  a₃ := by simp [gaussianCurve]
  a₆ := by simp [gaussianCurve]
  sq := by rw [← map_mul, gaussianUnit_sq, map_neg, map_one]

theorem charZero_of_gaussian (K : Type) [Field K] [Algebra GaussianField K] : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap GaussianField K).injective

def gaussianEndomorphism : PointEndomorphism gaussianCurve where
  map K _ _ := @rotation K _ (charZero_of_gaussian K) _ _ (rotationCurve_baseChange K)
  natural K M _ _ _ _ f P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp only [rotation_some, Point.map_some, map_neg, map_mul, AlgHom.commutes]

theorem gaussian_complexMultiplication : HasComplexMultiplication gaussianCurve 0 1 := by
  refine ⟨by norm_num, gaussianEndomorphism, fun K _ _ P => ?_⟩
  have := charZero_of_gaussian K
  change @rotation K _ (charZero_of_gaussian K) _ _ (rotationCurve_baseChange K)
    (@rotation K _ (charZero_of_gaussian K) _ _ (rotationCurve_baseChange K) P) = _
  rw [rotation_rotation, zero_smul, one_smul, zero_sub]

theorem neg_four_not_square : ¬IsSquare (((0 : ℤ) ^ 2 - 4 * 1 : ℤ) : ℚ_[2]) := by
  rintro ⟨x, hx⟩
  have hx' : (x / 2) * (x / 2) = -1 := by
    push_cast at hx
    field_simp
    linear_combination -hx
  have hn : ‖x / 2‖ ≤ 1 := by
    have := congrArg norm hx'
    rw [norm_mul, norm_neg, norm_one] at this
    nlinarith [norm_nonneg (x / 2)]
  let z : ℤ_[2] := ⟨x / 2, hn⟩
  have hz : z * z = -1 := Subtype.ext (by
    rw [PadicInt.coe_mul, PadicInt.coe_neg, PadicInt.coe_one]
    exact hx')
  have := congrArg (PadicInt.toZModPow 2) hz
  rw [map_mul, map_neg, map_one] at this
  revert this
  generalize PadicInt.toZModPow 2 z = c
  revert c
  decide

end Gaussian

theorem gaussianCurveRanks (hG : Statements.GeneratingClasses) : GaussianCurve := by
  intro 𝒜 w hE L _ _ _ U hU E
  have hE' : E = gaussianCurve := rfl
  have : E.IsElliptic := by rw [hE']; infer_instance
  have hcm : ComplexMultiplication E := ⟨0, 1, gaussian_complexMultiplication⟩
  have hf : ComplexMultiplicationFieldAtTwo E := ⟨0, 1, gaussian_complexMultiplication,
    neg_four_not_square⟩
  exact ⟨vanishes_of_density hU
      (vanishes_rank_of_complexMultiplication hG hE.toSemisimpleRealizationHypotheses E hcm),
    fun A hA hR => vanishes_of_density hU (vanishes_selmerCorank_of_field hG hE hA hR hf)⟩

end B0198.Twists
