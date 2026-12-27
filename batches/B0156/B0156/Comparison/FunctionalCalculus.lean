module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace B0156

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma conj_diagonal_comp_eq {U W : Matrix ι ι ℂ} (hU : star U * U = 1) (hU' : U * star U = 1)
    (hW : star W * W = 1) (hW' : W * star W = 1) {d e : ι → ℝ}
    (h : U * diagonal (fun i => (d i : ℂ)) * star U = W * diagonal (fun i => (e i : ℂ)) * star W)
    (f : ℝ → ℝ) :
    U * diagonal (fun i => (f (d i) : ℂ)) * star U =
      W * diagonal (fun i => (f (e i) : ℂ)) * star W := by
  obtain ⟨M, hM⟩ : ∃ M, M = star W * U := ⟨_, rfl⟩
  have hWl : ∀ X : Matrix ι ι ℂ, W * (star W * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hW', Matrix.one_mul]
  have hUl : ∀ X : Matrix ι ι ℂ, star U * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hWl' : ∀ X : Matrix ι ι ℂ, star W * (W * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have h1 : M * diagonal (fun i => (d i : ℂ)) = diagonal (fun i => (e i : ℂ)) * M := by
    have h' := congrArg (fun X => star W * X * U) h
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one, hWl'] at h'
    rw [hM, Matrix.mul_assoc, h']
  have h2 : M * diagonal (fun i => (f (d i) : ℂ)) = diagonal (fun i => (f (e i) : ℂ)) * M := by
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [mul_diagonal, diagonal_mul] at hij ⊢
    by_cases hz : M i j = 0
    · rw [hz, zero_mul, mul_zero]
    · have hc : (d j : ℂ) = e i := by
        apply mul_left_cancel₀ hz
        rw [hij, mul_comm]
      have hde : d j = e i := by exact_mod_cast hc
      rw [hde, mul_comm]
  have hMM : M * star M = 1 := by
    rw [hM, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU', Matrix.one_mul, hW]
  calc U * diagonal (fun i => (f (d i) : ℂ)) * star U =
        W * (M * diagonal (fun i => (f (d i) : ℂ)) * star M) * star W := by
          simp only [hM, star_mul, star_star, Matrix.mul_assoc, hW', Matrix.mul_one, hWl]
    _ = W * (diagonal (fun i => (f (e i) : ℂ)) * M * star M) * star W := by rw [h2]
    _ = W * diagonal (fun i => (f (e i) : ℂ)) * star W := by
          rw [Matrix.mul_assoc (diagonal _) M (star M), hMM, Matrix.mul_one]

section Frobenius

variable {m p : Type*} [Fintype m] [Fintype p]

noncomputable def frobeniusSq (X : Matrix m p ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (X i j)

lemma frobeniusSq_nonneg (X : Matrix m p ℂ) : 0 ≤ frobeniusSq X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma frobeniusSq_eq_re_trace (X : Matrix m p ℂ) : frobeniusSq X = (Xᴴ * X).trace.re := by
  simp only [frobeniusSq, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma frobeniusSq_unitary_mul [DecidableEq m] {U : Matrix m m ℂ} (hU : star U * U = 1)
    (X : Matrix m p ℂ) : frobeniusSq (U * X) = frobeniusSq X := by
  rw [frobeniusSq_eq_re_trace, frobeniusSq_eq_re_trace, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← star_eq_conjTranspose U, hU, Matrix.one_mul]

lemma frobeniusSq_mul_unitary [DecidableEq p] {W : Matrix p p ℂ} (hW : W * star W = 1)
    (X : Matrix m p ℂ) : frobeniusSq (X * W) = frobeniusSq X := by
  rw [frobeniusSq_eq_re_trace, frobeniusSq_eq_re_trace, conjTranspose_mul,
    Matrix.mul_assoc, trace_mul_comm Wᴴ]
  simp only [Matrix.mul_assoc]
  rw [← star_eq_conjTranspose W, hW, Matrix.mul_one]

lemma frobeniusSq_sub_comm (X Y : Matrix m p ℂ) : frobeniusSq (X - Y) = frobeniusSq (Y - X) := by
  unfold frobeniusSq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, ← Complex.normSq_neg, neg_sub]

end Frobenius

lemma frobeniusSq_diagonal_mul_sub (M : Matrix ι ι ℂ) (x y : ι → ℝ) :
    frobeniusSq (diagonal (fun i => (x i : ℂ)) * M - M * diagonal (fun i => (y i : ℂ))) =
      ∑ i, ∑ j, (x i - y j) ^ 2 * Complex.normSq (M i j) := by
  unfold frobeniusSq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal,
    show (x i : ℂ) * M i j - M i j * (y j : ℂ) = ((x i - y j : ℝ) : ℂ) * M i j by
      push_cast
      ring,
    Complex.normSq_mul, Complex.normSq_ofReal]
  ring

lemma frobeniusSq_conj_diagonal_sub {U W : Matrix ι ι ℂ} (hU : star U * U = 1)
    (hU' : U * star U = 1) (hW : star W * W = 1) (hW' : W * star W = 1) (x y : ι → ℝ) :
    frobeniusSq (U * diagonal (fun i => (x i : ℂ)) * star U -
        W * diagonal (fun i => (y i : ℂ)) * star W) =
      ∑ i, ∑ j, (x i - y j) ^ 2 * Complex.normSq ((star U * W) i j) := by
  have e : star U * (U * diagonal (fun i => (x i : ℂ)) * star U -
      W * diagonal (fun i => (y i : ℂ)) * star W) * W =
      diagonal (fun i => (x i : ℂ)) * (star U * W) - (star U * W) * diagonal (fun i => (y i : ℂ))
      := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul, hW, Matrix.mul_one]
  have hstar : star (star U) * star U = 1 := by rw [star_star, hU']
  rw [← frobeniusSq_diagonal_mul_sub, ← e, frobeniusSq_mul_unitary hW',
    frobeniusSq_unitary_mul hstar]

lemma frobeniusSq_conj_diagonal_comp_sub_le {U W : Matrix ι ι ℂ} (hU : star U * U = 1)
    (hU' : U * star U = 1) (hW : star W * W = 1) (hW' : W * star W = 1) (x y : ι → ℝ)
    {f : ℝ → ℝ} (hf : ∀ s t, |f s - f t| ≤ |s - t|) :
    frobeniusSq (U * diagonal (fun i => (f (x i) : ℂ)) * star U -
        W * diagonal (fun i => (f (y i) : ℂ)) * star W) ≤
      frobeniusSq (U * diagonal (fun i => (x i : ℂ)) * star U -
        W * diagonal (fun i => (y i : ℂ)) * star W) := by
  rw [frobeniusSq_conj_diagonal_sub hU hU' hW hW' (fun i => f (x i)) (fun i => f (y i)),
    frobeniusSq_conj_diagonal_sub hU hU' hW hW' x y]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  exact sq_le_sq.mpr (hf (x i) (y j))

end B0156
