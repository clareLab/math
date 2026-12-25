module

public import B0049.Median.Duality

@[expose] public section

namespace B0121

open Finset B0049
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_dual_vectors_sum_zero [FiniteDimensional ℝ E] {J : Type} [Fintype J] (s : J → ℝ)
    (hs : ∀ j, 0 ≤ s j) (X : J → E) :
    ∃ (q : J → E) (o : E), ∑ j, q j = 0 ∧ (∀ j, ‖q j‖ ≤ s j) ∧
      ∑ j, ⟪q j, X j⟫ = ∑ j, s j * ‖X j - o‖ := by
  classical
  set e := Fintype.equivFin J
  obtain ⟨f, hf0, hfw, hfM⟩ := exists_dual_vectors (w := fun i ↦ s (e.symm i))
    (fun i ↦ hs _) (fun i ↦ X (e.symm i))
  obtain ⟨o, ho⟩ := exists_medianValue_eq (w := fun i ↦ s (e.symm i))
    (fun i ↦ hs _) (fun i ↦ X (e.symm i))
  refine ⟨fun j ↦ f (e j), o, ?_, fun j ↦ ?_, ?_⟩
  · rw [← hf0]
    exact Fintype.sum_equiv e _ _ fun j ↦ rfl
  · simpa using hfw (e j)
  · have h1 : ∑ j, ⟪f (e j), X j⟫ = ∑ i, ⟪f i, X (e.symm i)⟫ :=
      Fintype.sum_equiv e _ _ fun j ↦ by simp
    have h2 : ∑ j, s j * ‖X j - o‖ = ∑ i, s (e.symm i) * ‖X (e.symm i) - o‖ :=
      Fintype.sum_equiv e _ _ fun j ↦ by simp
    rw [h1, h2, hfM, ho]

section Cut

variable {J : Type} [Fintype J] {k : ℕ} (σ : J → Fin k) (A : Finset (Fin k)) (y z : E)
  (P : J → E) (hP : ∀ j, P j = if σ j ∈ A then y else z)
include hP

omit [InnerProductSpace ℝ E] hP in
theorem sum_filter_not_eq_neg (F : J → E) (hF : ∑ j, F j = 0) :
    ∑ j with ¬σ j ∈ A, F j = -∑ j with σ j ∈ A, F j := by
  rw [eq_neg_iff_add_eq_zero, add_comm, sum_filter_add_sum_filter_not, hF]

theorem sum_inner_cut (F : J → E) (hF : ∑ j, F j = 0) :
    ∑ j, ⟪F j, P j⟫ = ⟪∑ j with σ j ∈ A, F j, y - z⟫ := by
  rw [← sum_filter_add_sum_filter_not univ (fun j ↦ σ j ∈ A)]
  have h1 : ∑ j with σ j ∈ A, ⟪F j, P j⟫ = ⟪∑ j with σ j ∈ A, F j, y⟫ := by
    rw [sum_inner]
    exact sum_congr rfl fun j hj ↦ by rw [hP, ite_eq_left (mem_filter.1 hj).2]
  have h2 : ∑ j with ¬σ j ∈ A, ⟪F j, P j⟫ = ⟪∑ j with ¬σ j ∈ A, F j, z⟫ := by
    rw [sum_inner]
    exact sum_congr rfl fun j hj ↦ by rw [hP, ite_eq_right (mem_filter.1 hj).2]
  rw [h1, h2, sum_filter_not_eq_neg σ A F hF, inner_neg_left, inner_sub_right]
  ring

omit [InnerProductSpace ℝ E] in
theorem sum_mul_norm_cut (s : J → ℝ) (o : E) :
    ∑ j, s j * ‖P j - o‖ =
      (∑ j with σ j ∈ A, s j) * ‖y - o‖ + (∑ j with ¬σ j ∈ A, s j) * ‖z - o‖ := by
  rw [← sum_filter_add_sum_filter_not univ (fun j ↦ σ j ∈ A), sum_mul, sum_mul]
  congr 1
  · exact sum_congr rfl fun j hj ↦ by rw [hP, ite_eq_left (mem_filter.1 hj).2]
  · exact sum_congr rfl fun j hj ↦ by rw [hP, ite_eq_right (mem_filter.1 hj).2]

theorem cut_bound (w s : J → ℝ) (hw : ∀ j, 0 ≤ w j) (X B : J → E) (hB : ∀ j, ‖B j‖ ≤ 1)
    (hsw : ∀ j, s j = w j * (1 - ‖B j‖)) (hBs : ∑ j, w j • B j = 0) (q : J → E) (o : E)
    (hq0 : ∑ j, q j = 0) (hqs : ∀ j, ‖q j‖ ≤ s j)
    (hqM : ∑ j, ⟪q j, X j⟫ = ∑ j, s j * ‖X j - o‖) :
    ∑ j, w j * ⟪B j, X j⟫ - ∑ j, w j * ‖X j - P j‖ ≤
      (‖∑ j with σ j ∈ A, w j • B j‖ + ‖∑ j with σ j ∈ A, q j‖ / 2 +
        |∑ j with σ j ∈ A, s j - (∑ j, s j) / 2| / 2 - (∑ j, s j) / 4) * ‖y - z‖ := by
  have hs : ∀ j, 0 ≤ s j := fun j ↦ by rw [hsw]; exact mul_nonneg (hw j) (by linarith [hB j])
  set l := ‖y - z‖
  set gA := ∑ j with σ j ∈ A, w j • B j
  set qA := ∑ j with σ j ∈ A, q j
  set a := ∑ j with σ j ∈ A, s j
  set D := ∑ j, s j
  set M := ∑ j, s j * ‖X j - o‖
  set T := ∑ j, s j * ‖X j - P j‖
  have step1 : ∑ j, w j * ⟪B j, X j⟫ - ∑ j, w j * ‖X j - P j‖ ≤ ‖gA‖ * l - T := by
    have e : ∑ j, w j * ⟪B j, X j⟫ =
        ∑ j, w j * ⟪B j, X j - P j⟫ + ∑ j, ⟪w j • B j, P j⟫ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [inner_sub_right, real_inner_smul_left]
      ring
    have e2 := sum_inner_cut σ A y z P hP (fun j ↦ w j • B j) hBs
    have hp : ∑ j, w j * ⟪B j, X j - P j⟫ ≤ ∑ j, (w j - s j) * ‖X j - P j‖ := by
      refine sum_le_sum fun j _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (real_inner_le_norm (B j) (X j - P j)) (hw j)
      have e3 : (w j - s j) * ‖X j - P j‖ = w j * (‖B j‖ * ‖X j - P j‖) := by
        rw [hsw]
        ring
      linarith
    have hg : ⟪gA, y - z⟫ ≤ ‖gA‖ * l := real_inner_le_norm _ _
    have e4 : ∑ j, (w j - s j) * ‖X j - P j‖ = ∑ j, w j * ‖X j - P j‖ - T := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [e]
    linarith
  have step2 : M - ‖qA‖ * l ≤ T := by
    have h1 : ∑ j, ⟪q j, X j - P j⟫ ≤ T := sum_le_sum fun j _ ↦
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hqs j) (norm_nonneg _))
    have h2 : ∑ j, ⟪q j, X j - P j⟫ = M - ⟪qA, y - z⟫ := by
      simp only [inner_sub_right, sum_sub_distrib]
      rw [hqM, sum_inner_cut σ A y z P hP q hq0, inner_sub_right]
    have h3 : ⟪qA, y - z⟫ ≤ ‖qA‖ * l := real_inner_le_norm _ _
    linarith
  have hb0 : 0 ≤ ∑ j with ¬σ j ∈ A, s j := sum_nonneg fun j _ ↦ hs j
  have ha0 : 0 ≤ a := sum_nonneg fun j _ ↦ hs j
  have hab : a + ∑ j with ¬σ j ∈ A, s j = D := sum_filter_add_sum_filter_not _ _ _
  have step3 : a * ‖y - o‖ + (D - a) * ‖z - o‖ - M ≤ T := by
    have h1 : ∑ j, s j * ‖P j - o‖ - M ≤ T := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun j _ ↦ ?_
      have h2 : ‖P j - o‖ ≤ ‖X j - P j‖ + ‖X j - o‖ := by
        calc ‖P j - o‖ = ‖(X j - o) - (X j - P j)‖ := by congr 1; abel
          _ ≤ ‖X j - o‖ + ‖X j - P j‖ := norm_sub_le _ _
          _ = ‖X j - P j‖ + ‖X j - o‖ := add_comm _ _
      nlinarith [hs j]
    rw [sum_mul_norm_cut σ A y z P hP s o] at h1
    rw [show D - a = ∑ j with ¬σ j ∈ A, s j by linarith]
    exact h1
  have hY : l ≤ ‖y - o‖ + ‖z - o‖ := by
    calc l = ‖(y - o) - (z - o)‖ := by rw [show (y - o) - (z - o) = y - z by abel]
      _ ≤ ‖y - o‖ + ‖z - o‖ := norm_sub_le _ _
  have step4 : D / 2 * l - |a - D / 2| * l ≤ a * ‖y - o‖ + (D - a) * ‖z - o‖ := by
    have hc1 : D / 2 - |a - D / 2| ≤ a := by linarith [neg_abs_le (a - D / 2)]
    have hc2 : D / 2 - |a - D / 2| ≤ D - a := by linarith [le_abs_self (a - D / 2)]
    have hc0 : 0 ≤ D / 2 - |a - D / 2| := by
      rw [sub_nonneg, abs_le]
      constructor <;> linarith
    have hn1 := norm_nonneg (y - o)
    have hn2 := norm_nonneg (z - o)
    nlinarith [mul_le_mul_of_nonneg_right hc1 hn1, mul_le_mul_of_nonneg_right hc2 hn2,
      mul_le_mul_of_nonneg_left hY hc0]
  have e5 : (‖gA‖ + ‖qA‖ / 2 + |a - D / 2| / 2 - D / 4) * l =
      ‖gA‖ * l + ‖qA‖ * l / 2 + |a - D / 2| * l / 2 - D / 2 * l / 2 := by ring
  rw [e5]
  linarith

end Cut

end B0121
