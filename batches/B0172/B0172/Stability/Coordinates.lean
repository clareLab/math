module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0172

open InnerProductSpace Finset Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eq_sum_inner_smul_of_mem_span {v : ℕ → E} (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫ = 0)
    (hv1 : ∀ a, v a = 0 ∨ ‖v a‖ = 1) {s : Finset ℕ} {x : E}
    (hx : x ∈ span ℝ (v '' (s : Set ℕ))) : x = ∑ j ∈ s, ⟪v j, x⟫ • v j := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := hy
    rw [sum_eq_single k (fun j _ hjk ↦ by rw [hv j k hjk, zero_smul])
      (fun h ↦ absurd hk h)]
    rcases hv1 k with h | h
    · rw [h, smul_zero]
    · rw [real_inner_self_eq_norm_sq, h, one_pow, one_smul]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [inner_add_right, add_smul, sum_add_distrib]
    rw [← hx, ← hy]
  | smul a x _ hx =>
    conv_lhs => rw [hx]
    rw [smul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, mul_smul]

noncomputable def gramSchmidtCoordinate (f : ℕ → E) (i j : ℕ) : ℝ :=
  ⟪gramSchmidtNormed ℝ f j, f i⟫

theorem gramSchmidtCoordinate_eq_zero (f : ℕ → E) {i j : ℕ} (h : i < j) :
    gramSchmidtCoordinate f i j = 0 := by
  rw [gramSchmidtCoordinate, gramSchmidtNormed, real_inner_smul_left,
    gramSchmidt_inv_triangular ℝ f h, mul_zero]

theorem gramSchmidtNormed_eq_zero_or (f : ℕ → E) (a : ℕ) :
    gramSchmidtNormed ℝ f a = 0 ∨ ‖gramSchmidtNormed ℝ f a‖ = 1 := by
  by_cases h : gramSchmidtNormed ℝ f a = 0
  · exact Or.inl h
  · exact Or.inr (gramSchmidtNormed_unit_length' h)

theorem inner_gramSchmidtNormed_eq_zero (f : ℕ → E) {a b : ℕ} (h : a ≠ b) :
    ⟪gramSchmidtNormed ℝ f a, gramSchmidtNormed ℝ f b⟫ = 0 := by
  rw [gramSchmidtNormed, gramSchmidtNormed, real_inner_smul_left, real_inner_smul_right,
    gramSchmidt_orthogonal ℝ f h, mul_zero, mul_zero]

theorem abs_gramSchmidtCoordinate_le (f : ℕ → E) (i j : ℕ) :
    |gramSchmidtCoordinate f i j| ≤ ‖f i‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rcases gramSchmidtNormed_eq_zero_or f j with h | h
  · rw [h, norm_zero, zero_mul]
    exact norm_nonneg _
  · rw [h, one_mul]

theorem eq_sum_gramSchmidtCoordinate (f : ℕ → E) {i N : ℕ} (hi : i < N) :
    f i = ∑ j ∈ range N, gramSchmidtCoordinate f i j • gramSchmidtNormed ℝ f j := by
  have hmem : f i ∈ span ℝ (gramSchmidtNormed ℝ f '' ((range (i + 1) : Finset ℕ) : Set ℕ)) := by
    have e : ((range (i + 1) : Finset ℕ) : Set ℕ) = Set.Iic i := by
      ext j
      simp
    rw [e, span_gramSchmidtNormed, span_gramSchmidt_Iic]
    exact subset_span ⟨i, Set.mem_Iic.2 le_rfl, rfl⟩
  have h := eq_sum_inner_smul_of_mem_span (fun a b hab ↦ inner_gramSchmidtNormed_eq_zero f hab)
    (gramSchmidtNormed_eq_zero_or f) hmem
  rw [h]
  refine sum_subset (range_subset_range.2 (by omega)) fun j hj hj' ↦ ?_
  have : i < j := by simp at hj hj'; omega
  rw [← gramSchmidtCoordinate, gramSchmidtCoordinate_eq_zero f this, zero_smul]

theorem inner_eq_sum_gramSchmidtCoordinate (f : ℕ → E) {i l N : ℕ} (hi : i < N) :
    ⟪f i, f l⟫ = ∑ j ∈ range N, gramSchmidtCoordinate f i j * gramSchmidtCoordinate f l j := by
  conv_lhs => rw [eq_sum_gramSchmidtCoordinate f hi]
  rw [sum_inner]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [real_inner_smul_left, gramSchmidtCoordinate]

noncomputable def coordinateVector (c : ℕ → ℕ → ℝ) (N i : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j ↦ c i j

theorem inner_coordinateVector (c : ℕ → ℕ → ℝ) (N i l : ℕ) :
    ⟪coordinateVector c N i, coordinateVector c N l⟫ = ∑ j ∈ range N, c i j * c l j := by
  rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [coordinateVector, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
  ring

theorem norm_coordinateVector_sq (c : ℕ → ℕ → ℝ) (N i : ℕ) :
    ‖coordinateVector c N i‖ ^ 2 = ∑ j ∈ range N, c i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coordinateVector]
  simp_rw [sq]

end B0172
