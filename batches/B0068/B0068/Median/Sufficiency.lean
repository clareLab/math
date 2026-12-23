module

public import B0068.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

@[expose] public section

namespace B0068

open MeasureTheory ProbabilityTheory Real Set B0049 EuclideanGeometry
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [DecidableEq E]

theorem medianValue_eq_of_two {k : ℕ} [NeZero k] {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : Fin k → E} {y₁ y₂ : E} (hne : y₁ ≠ y₂) (hx : ∀ i, x i ∈ convexHull ℝ {y₁, y₂})
    (hpos : ∀ i, 0 < w i → x i = y₁ ∨ x i = y₂)
    (hmin : min (∑ i with x i = y₁, w i) (∑ i with x i = y₂, w i) = bestBlockValue w) :
    medianValue w x = bestBlockValue w * firstIntrinsicVolume x := by
  obtain ⟨V, hV⟩ : ∃ V, bestBlockValue w = V := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ bestBlockValue_nonneg w hw
  refine le_antisymm (medianValue_le_firstIntrinsicVolume w hw x) ?_
  rw [hV] at hmin ⊢
  set y : Fin 3 → E := ![y₁, y₂, y₂] with hy
  set β : Fin k → Fin 3 := fun i ↦ if x i = y₁ then 0 else 1 with hβ
  have hxβ : ∀ i, 0 < w i → x i = y (β i) := by
    intro i hi
    simp only [hβ]
    split_ifs with h
    · exact h
    · exact (hpos i hi).resolve_left h
  have hM := medianValue_congr_of_pos hw hxβ
  have hd : 0 < ‖y₂ - y₁‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  set e : E := ‖y₂ - y₁‖⁻¹ • (y₂ - y₁) with he
  have hen : ‖e‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 (Ne.symm hne))
  set F : Fin 3 → E := ![-(V • e), V • e, 0] with hF
  have hF0 : ∑ j, F j = 0 := by
    rw [Fin.sum_univ_three]
    simp [hF]
  have hnV : ‖V • e‖ = V := by rw [norm_smul, hen, Real.norm_of_nonneg hV0, mul_one]
  have hFs : ∀ j, ‖F j‖ ≤ blockSum w β j := by
    intro j
    rcases fin_three_cases j with rfl | rfl | rfl
    · have h := le_blockSum_of_imp hw (x := x) (z := y₁) (β := β) (j := 0) fun i hi ↦ by
        simp only [hβ, hi, ite_true]
      show ‖-(V • e)‖ ≤ _
      rw [norm_neg, hnV]
      have hV1 : V ≤ ∑ i with x i = y₁, w i := by
        rw [← hmin]
        exact min_le_left _ _
      exact hV1.trans h
    · have h := le_blockSum_of_imp hw (x := x) (z := y₂) (β := β) (j := 1) fun i hi ↦ by
        simp only [hβ, hi, Ne.symm hne, ite_false]
      show ‖V • e‖ ≤ _
      rw [hnV]
      have hV2 : V ≤ ∑ i with x i = y₂, w i := by
        rw [← hmin]
        exact min_le_right _ _
      exact hV2.trans h
    · show ‖(0 : E)‖ ≤ _
      rw [norm_zero]
      exact Finset.sum_nonneg fun i _ ↦ hw i
  have hdual := medianValue_ge_of_block_dual w hw β y F hF0 hFs
  have hval : ∑ j, ⟪F j, y j⟫ = V * ‖y₂ - y₁‖ := by
    rw [Fin.sum_univ_three]
    show ⟪-(V • e), y₁⟫ + ⟪V • e, y₂⟫ + ⟪(0 : E), y₂⟫ = V * ‖y₂ - y₁‖
    rw [inner_zero_left, add_zero, inner_neg_left, neg_add_eq_sub, ← inner_sub_right, he,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc (‖y₂ - y₁‖⁻¹),
      inv_mul_cancel₀ hd.ne', one_mul]
  have hμ : firstIntrinsicVolume x ≤ ‖y₂ - y₁‖ := by
    have h := firstIntrinsicVolume_le_of_mem_convexHull (y := y) fun i ↦
      convexHull_mono (by
        intro z hz
        rcases hz with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩) (hx i)
    have e1 : y 0 = y₁ := rfl
    have e2 : y 1 = y₂ := rfl
    have e3 : y 2 = y₂ := rfl
    rw [e1, e2, e3, sub_self, norm_zero, norm_sub_rev y₁ y₂] at h
    linarith
  rw [hM]
  calc V * firstIntrinsicVolume x ≤ V * ‖y₂ - y₁‖ := mul_le_mul_of_nonneg_left hμ hV0
    _ = ∑ j, ⟪F j, y j⟫ := hval.symm
    _ ≤ _ := hdual

theorem medianValue_eq_of_triangle {k : ℕ} [NeZero k] {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : Fin k → E} {y : Fin 3 → E} (hind : AffineIndependent ℝ y)
    (hx : ∀ i, x i ∈ convexHull ℝ (range y)) (hpos : ∀ i, 0 < w i → x i ∈ range y)
    (hω : ∀ j, ∑ i with x i = y j, w i =
      bestBlockValue w * cos (∠ (y (j + 1)) (y j) (y (j + 2)) / 2)) :
    medianValue w x = bestBlockValue w * firstIntrinsicVolume x := by
  obtain ⟨V, hV⟩ : ∃ V, bestBlockValue w = V := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ bestBlockValue_nonneg w hw
  refine le_antisymm (medianValue_le_firstIntrinsicVolume w hw x) ?_
  rw [hV] at hω ⊢
  have hinj : Function.Injective y := hind.injective
  set β : Fin k → Fin 3 := fun i ↦ if x i = y 0 then 0 else if x i = y 1 then 1 else 2
    with hβ
  have hxβ : ∀ i, 0 < w i → x i = y (β i) := fun i hi ↦ eq_ite_three hinj (hpos i hi)
  have hM := medianValue_congr_of_pos hw hxβ
  have hne : ∀ a b : Fin 3, a ≠ b → y b - y a ≠ 0 := fun a b hab ↦
    sub_ne_zero.2 (hinj.ne hab.symm)
  set F : Fin 3 → E := fun j ↦ (-(V / 2)) • (‖y (j + 1) - y j‖⁻¹ • (y (j + 1) - y j) +
    ‖y (j + 2) - y j‖⁻¹ • (y (j + 2) - y j)) with hF
  have hFs : ∀ j, ‖F j‖ ≤ blockSum w β j := by
    intro j
    have h1 : j ≠ j + 1 := by rcases fin_three_cases j with rfl | rfl | rfl <;> decide
    have h2 : j ≠ j + 2 := by rcases fin_three_cases j with rfl | rfl | rfl <;> decide
    have hang : ∠ (y (j + 1)) (y j) (y (j + 2)) =
        InnerProductGeometry.angle (y (j + 1) - y j) (y (j + 2) - y j) := rfl
    have hn : ‖F j‖ = V * cos (∠ (y (j + 1)) (y j) (y (j + 2)) / 2) := by
      simp only [hF]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith),
        norm_add_unit_eq (hne _ _ h1) (hne _ _ h2)]
      rw [hang]
      ring
    rw [hn, ← hω j]
    exact le_blockSum_of_imp hw fun i hi ↦ ite_three_eq hinj hi
  have hflip : ∀ a b : Fin 3,
      ‖y a - y b‖⁻¹ • (y a - y b) = -(‖y b - y a‖⁻¹ • (y b - y a)) := fun a b ↦ by
    rw [norm_sub_rev, ← smul_neg, neg_sub]
  have hF0 : ∑ j, F j = 0 := by
    rw [Fin.sum_univ_three]
    simp only [hF, Fin.reduceAdd]
    rw [hflip 0 1, hflip 1 2, hflip 0 2]
    module
  have hpair : ∀ a b : Fin 3, a ≠ b →
      ⟪‖y b - y a‖⁻¹ • (y b - y a), y a⟫ + ⟪‖y a - y b‖⁻¹ • (y a - y b), y b⟫ =
        -‖y b - y a‖ := by
    intro a b hab
    have hd : 0 < ‖y b - y a‖ := norm_pos_iff.2 (hne a b hab)
    have e2 : y a - y b = -(y b - y a) := (neg_sub _ _).symm
    rw [hflip a b, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right, e2, inner_neg_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc (‖y b - y a‖⁻¹),
      inv_mul_cancel₀ hd.ne', one_mul]
  have h01 := hpair 0 1 (by decide)
  have h12 := hpair 1 2 (by decide)
  have h20 := hpair 2 0 (by decide)
  simp only [real_inner_smul_left] at h01 h12 h20
  have hval : ∑ j, ⟪F j, y j⟫ = V * ((‖y 1 - y 0‖ + ‖y 2 - y 1‖ + ‖y 0 - y 2‖) / 2) := by
    rw [Fin.sum_univ_three]
    simp only [hF, Fin.reduceAdd, real_inner_smul_left, inner_add_left]
    linear_combination (-(V / 2)) * (h01 + h12 + h20)
  have hμ := firstIntrinsicVolume_le_of_mem_convexHull hx
  rw [norm_sub_rev (y 0) (y 1), norm_sub_rev (y 1) (y 2), norm_sub_rev (y 2) (y 0)] at hμ
  have hdual := medianValue_ge_of_block_dual w hw β y F hF0 hFs
  rw [hM]
  calc V * firstIntrinsicVolume x ≤
        V * ((‖y 1 - y 0‖ + ‖y 2 - y 1‖ + ‖y 0 - y 2‖) / 2) := mul_le_mul_of_nonneg_left hμ hV0
    _ = ∑ j, ⟪F j, y j⟫ := hval.symm
    _ ≤ _ := hdual

theorem medianValue_eq_of_cases {k : ℕ} [NeZero k] {w : Fin k → ℝ} {x : Fin k → E}
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ∈ convexHull ℝ (x '' {i | 0 < w i}))
    (h : (∃ y₁ y₂, y₁ ≠ y₂ ∧ x '' {i | 0 < w i} = {y₁, y₂} ∧
          min (∑ i with x i = y₁, w i) (∑ i with x i = y₂, w i) = bestBlockValue w) ∨
        ∃ y : Fin 3 → E, AffineIndependent ℝ y ∧ x '' {i | 0 < w i} = range y ∧
          ∀ j, ∑ i with x i = y j, w i =
            bestBlockValue w * cos (∠ (y (j + 1)) (y j) (y (j + 2)) / 2)) :
    medianValue w x = bestBlockValue w * firstIntrinsicVolume x := by
  rcases h with ⟨y₁, y₂, hne, hY, hmin⟩ | ⟨y, hind, hY, hω⟩
  · refine medianValue_eq_of_two hw hne (fun i ↦ by rw [← hY]; exact hx i) (fun i hi ↦ ?_) hmin
    have h := mem_image_of_mem x (show i ∈ {i | 0 < w i} from hi)
    rw [hY] at h
    simpa using h
  · refine medianValue_eq_of_triangle hw hind (fun i ↦ by rw [← hY]; exact hx i) (fun i hi ↦ ?_) hω
    rw [← hY]
    exact mem_image_of_mem x hi

end B0068
