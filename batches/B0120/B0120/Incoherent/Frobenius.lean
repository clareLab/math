module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace B0120

open Module Matrix ComplexConjugate ComplexOrder

section Basic

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

noncomputable def vectorNormSq (v : n → ℂ) : ℝ :=
  ∑ a, ‖v a‖ ^ 2

noncomputable def frobeniusSq (A : Matrix m n ℂ) : ℝ :=
  ∑ a, ∑ b, ‖A a b‖ ^ 2

theorem vectorNormSq_nonneg (v : n → ℂ) : 0 ≤ vectorNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusSq_nonneg (A : Matrix m n ℂ) : 0 ≤ frobeniusSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem re_star_dotProduct_self (v : n → ℂ) : (star v ⬝ᵥ v).re = vectorNormSq v := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', vectorNormSq,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem trace_mul_conjTranspose (A : Matrix m n ℂ) :
    (A * Aᴴ).trace = (frobeniusSq A : ℂ) := by
  rw [frobeniusSq, Complex.ofReal_sum, trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

theorem trace_conjTranspose_mul (A : Matrix m n ℂ) :
    (Aᴴ * A).trace = (frobeniusSq A : ℂ) := by
  rw [trace_mul_comm, trace_mul_conjTranspose]

theorem frobeniusSq_conjTranspose (A : Matrix m n ℂ) : frobeniusSq Aᴴ = frobeniusSq A := by
  have h := trace_mul_conjTranspose Aᴴ
  rw [conjTranspose_conjTranspose, trace_conjTranspose_mul] at h
  exact_mod_cast h.symm

theorem re_dotProduct_le (v w : n → ℂ) :
    (star v ⬝ᵥ w).re ≤ (vectorNormSq v + vectorNormSq w) / 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, vectorNormSq]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : (star (v a) * w a).re ≤ ‖star (v a) * w a‖ := Complex.re_le_norm _
  rw [norm_mul, norm_star] at h1
  nlinarith [sq_nonneg (‖v a‖ - ‖w a‖)]

theorem norm_trace_mul_le (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    ‖(A * B).trace‖ ≤ (frobeniusSq A + frobeniusSq B) / 2 := by
  simp only [trace, diag, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ a, ‖∑ b, A a b * B b a‖ ≤ ∑ b, (‖A a b‖ ^ 2 + ‖B b a‖ ^ 2) / 2 := fun a =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
      rw [norm_mul]
      nlinarith [sq_nonneg (‖A a b‖ - ‖B b a‖)])
  refine (Finset.sum_le_sum fun a _ => h a).trans (le_of_eq ?_)
  simp only [frobeniusSq, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => ‖B b a‖ ^ 2)]

theorem re_dotProduct_mulVec_mul_conjTranspose (N : Matrix m n ℂ) (v : m → ℂ) :
    (star v ⬝ᵥ ((N * Nᴴ) *ᵥ v)).re = vectorNormSq (Nᴴ *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← re_star_dotProduct_self, star_mulVec,
    conjTranspose_conjTranspose]

end Basic

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem re_trace_le_rank {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (h : ∀ v, (star v ⬝ᵥ (H *ᵥ v)).re ≤ vectorNormSq v) : H.trace.re ≤ H.rank := by
  rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hle : ∀ i, hH.eigenvalues i ≤ 1 := fun i => by
    rw [hH.eigenvalues_eq]
    have hn : star ⇑(hH.eigenvectorBasis i) ⬝ᵥ ⇑(hH.eigenvectorBasis i) = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hH.eigenvectorBasis.orthonormal.1 i]
      simp
    have h1 := h ⇑(hH.eigenvectorBasis i)
    rw [← re_star_dotProduct_self, hn, Complex.one_re] at h1
    exact h1
  have hsum : ∑ i, hH.eigenvalues i ≤ ∑ i, if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0 :=
    Finset.sum_le_sum fun i _ => by
      split_ifs with hi
      · exact hle i
      · exact le_of_eq (not_not.1 hi)
  rw [Finset.sum_boole] at hsum
  simp only [Complex.re_sum]
  exact hsum

theorem frobeniusSq_le_rank {m : Type*} [Fintype m] (N : Matrix n m ℂ)
    (h : ∀ v, vectorNormSq (Nᴴ *ᵥ v) ≤ vectorNormSq v) : frobeniusSq N ≤ N.rank := by
  have h1 := re_trace_le_rank (isHermitian_mul_conjTranspose_self N) fun v => by
    rw [re_dotProduct_mulVec_mul_conjTranspose]
    exact h v
  rw [trace_mul_conjTranspose, Complex.ofReal_re, rank_self_mul_conjTranspose] at h1
  exact h1

theorem sum_eigenvalues_sq {α : Matrix n n ℂ} (hα : α.IsHermitian) :
    ∑ i, hα.eigenvalues i ^ 2 = frobeniusSq α := by
  have hs := hα.spectral_theorem
  set U : Matrix n n ℂ := (hα.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hα.eigenvalues)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hα.eigenvectorUnitary
  have e1 : α = U * D * star U := by
    rw [hs.trans (Unitary.conjStarAlgAut_apply _ _)]
  have e2 : α * αᴴ = U * (D * D) * star U := by
    rw [hα.eq, e1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul]
  have e3 : (α * αᴴ).trace = (D * D).trace := by
    rw [e2, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [trace_mul_conjTranspose] at e3
  have e4 : (D * D).trace = ((∑ i, hα.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    simp [D, trace, diagonal_mul_diagonal, sq]
  rw [e4] at e3
  exact_mod_cast e3.symm

theorem sq_re_trace_le {α : Matrix n n ℂ} (hα : α.IsHermitian) :
    α.trace.re ^ 2 ≤ α.rank * frobeniusSq α := by
  rw [hα.trace_eq_sum_eigenvalues, hα.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    ← sum_eigenvalues_sq hα]
  simp only [Complex.re_sum]
  change (∑ i, hα.eigenvalues i) ^ 2 ≤ _
  have e : ∑ i, hα.eigenvalues i =
      ∑ i, (if hα.eigenvalues i ≠ 0 then (1 : ℝ) else 0) * hα.eigenvalues i :=
    Finset.sum_congr rfl fun i _ => by
      split_ifs with hi
      · ring
      · rw [not_not.1 hi, mul_zero]
  rw [e]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  congr 1
  have e2 : ∀ i, (if hα.eigenvalues i ≠ 0 then (1 : ℝ) else 0) ^ 2 =
      if hα.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := fun i => by split_ifs <;> norm_num
  simp only [e2, Finset.sum_boole]

end Spectral

section Families

variable {n n' p J : Type*} [Fintype n] [Fintype n'] [Fintype p] [Fintype J] [DecidableEq n]
  [DecidableEq n']

theorem sum_vectorNormSq_conjTranspose_mulVec (Y : J → Matrix n p ℂ)
    (hY : ∑ j, Y j * (Y j)ᴴ = 1) (v : n → ℂ) :
    ∑ j, vectorNormSq ((Y j)ᴴ *ᵥ v) = vectorNormSq v := by
  simp only [← re_dotProduct_mulVec_mul_conjTranspose, ← Complex.re_sum, ← dotProduct_sum,
    ← Matrix.sum_mulVec, hY, one_mulVec, re_star_dotProduct_self]

theorem vectorNormSq_sum_mulVec_le (Y : J → Matrix n p ℂ) (hY : ∑ j, Y j * (Y j)ᴴ = 1)
    (z : J → p → ℂ) : vectorNormSq (∑ j, Y j *ᵥ z j) ≤ ∑ j, vectorNormSq (z j) := by
  set y := ∑ j, Y j *ᵥ z j
  have e : vectorNormSq y = ∑ j, (star ((Y j)ᴴ *ᵥ y) ⬝ᵥ z j).re := by
    rw [← re_star_dotProduct_self, ← Complex.re_sum]
    congr 1
    conv_lhs => rw [show y = ∑ j, Y j *ᵥ z j from rfl]
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
  have h1 : ∑ j, (star ((Y j)ᴴ *ᵥ y) ⬝ᵥ z j).re ≤
      ∑ j, (vectorNormSq ((Y j)ᴴ *ᵥ y) + vectorNormSq (z j)) / 2 :=
    Finset.sum_le_sum fun j _ => re_dotProduct_le _ _
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_vectorNormSq_conjTranspose_mulVec Y hY] at h1
  linarith

theorem frobeniusSq_le_rank_of_sum_eq_one (X : J → Matrix n p ℂ) (Y : J → Matrix n' p ℂ)
    (hX : ∑ j, X j * (X j)ᴴ = 1) (hY : ∑ j, Y j * (Y j)ᴴ = 1) (c : J → ℂ)
    (hc : ∀ j, ‖c j‖ ≤ 1) :
    frobeniusSq (∑ j, c j • (X j * (Y j)ᴴ)) ≤ (∑ j, c j • (X j * (Y j)ᴴ)).rank := by
  refine frobeniusSq_le_rank _ fun v => ?_
  have e : (∑ j, c j • (X j * (Y j)ᴴ))ᴴ *ᵥ v = ∑ j, Y j *ᵥ (star (c j) • ((X j)ᴴ *ᵥ v)) := by
    rw [conjTranspose_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, smul_mulVec,
      mulVec_smul, ← mulVec_mulVec]
  rw [e]
  refine (vectorNormSq_sum_mulVec_le Y hY _).trans ?_
  rw [← sum_vectorNormSq_conjTranspose_mulVec X hX v]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [vectorNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_star, mul_pow]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : ‖c j‖ ^ 2 ≤ 1 := by
    have := hc j
    nlinarith [norm_nonneg (c j)]
  nlinarith [sq_nonneg ‖((X j)ᴴ *ᵥ v) a‖]

theorem sum_frobeniusSq_conjTranspose_mul (X : J → Matrix n p ℂ) (hX : ∑ j, X j * (X j)ᴴ = 1)
    (i : J) : ∑ j, frobeniusSq ((X i)ᴴ * X j) = frobeniusSq (X i) := by
  have h : ∀ j, (frobeniusSq ((X i)ᴴ * X j) : ℂ) = ((X i)ᴴ * (X j * (X j)ᴴ) * X i).trace :=
    fun j => by
      rw [← trace_mul_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
  have h2 : ((∑ j, frobeniusSq ((X i)ᴴ * X j) : ℝ) : ℂ) = (frobeniusSq (X i) : ℂ) := by
    push_cast
    simp only [h]
    rw [← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hX, Matrix.mul_one,
      trace_conjTranspose_mul]
  exact_mod_cast h2

end Families

theorem rank_conjTranspose_mul_le_of_eq {n n' p : Type*} [Fintype n] [Fintype n'] [Fintype p]
    [DecidableEq p] (X : Matrix n p ℂ) (Y : Matrix n' p ℂ) (h : Xᴴ * X = Yᴴ * Y) :
    (Xᴴ * X).rank ≤ (X * Yᴴ).rank := by
  have e1 : (Xᴴ * X).rank = ((Xᴴ * X) * (Xᴴ * X)ᴴ).rank := (rank_self_mul_conjTranspose _).symm
  have e2 : (Xᴴ * X) * (Xᴴ * X)ᴴ = Xᴴ * (X * Yᴴ) * Y := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    conv_lhs => rw [show Xᴴ * X * (Xᴴ * X) = Xᴴ * X * (Yᴴ * Y) by rw [← h]]
    simp only [Matrix.mul_assoc]
  rw [e1, e2]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end B0120
