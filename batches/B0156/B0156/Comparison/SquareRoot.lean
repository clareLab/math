module

public import B0156.Comparison.FunctionalCalculus
public import B0156.Concentration.MatrixExponential

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

section Hermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def hermitianFunction {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix ι ι ℂ)

lemma hermitianFunction_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {U : Matrix ι ι ℂ}
    (hU : star U * U = 1) (hU' : U * star U = 1) {d : ι → ℝ}
    (h : A = U * diagonal (fun i => (d i : ℂ)) * star U) (f : ℝ → ℝ) :
    hermitianFunction hA f = U * diagonal (fun i => (f (d i) : ℂ)) * star U :=
  conj_diagonal_comp_eq (star_mul_unitary hA) (unitary_mul_star hA) hU hU'
    ((eq_conj_diagonal hA).symm.trans h) f

lemma conj_diagonal_mul_self {V : Matrix ι ι ℂ} (hV : star V * V = 1) (r : ι → ℝ) :
    V * diagonal (fun i => (r i : ℂ)) * star V * (V * diagonal (fun i => (r i : ℂ)) * star V) =
      V * diagonal (fun i => ((r i ^ 2 : ℝ) : ℂ)) * star V := by
  have hd : diagonal (fun i => ((r i ^ 2 : ℝ) : ℂ)) =
      diagonal (fun i => (r i : ℂ)) * diagonal (fun i => (r i : ℂ)) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    push_cast
    ring
  rw [hd]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star V) V, hV, Matrix.one_mul]

lemma hermitianFunction_sqrt_eq {P R : Matrix ι ι ℂ} (hP : P.IsHermitian) {V : Matrix ι ι ℂ}
    (hV : star V * V = 1) (hV' : V * star V = 1) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hR : R = V * diagonal (fun i => (r i : ℂ)) * star V) (hPR : P = R * R) :
    hermitianFunction hP Real.sqrt = R := by
  have hRR : R * R = V * diagonal (fun i => ((r i ^ 2 : ℝ) : ℂ)) * star V := by
    rw [hR]
    exact conj_diagonal_mul_self hV r
  rw [hermitianFunction_eq hP hV hV' (hPR.trans hRR) Real.sqrt, hR]
  simp only [Real.sqrt_sq (hr _)]

lemma isHermitian_conj_diagonal (V : Matrix ι ι ℂ) (r : ι → ℝ) :
    (V * diagonal (fun i => (r i : ℂ)) * star V).IsHermitian := by
  have hd : (diagonal (fun i => (r i : ℂ)))ᴴ = diagonal (fun i => (r i : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp [Complex.conj_ofReal]
  rw [IsHermitian, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hd, Matrix.mul_assoc]

lemma mul_self_eq_conj_diagonal {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A * A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have h := conj_diagonal_mul_self (star_mul_unitary hA) hA.eigenvalues
  rw [← (eq_conj_diagonal hA)] at h
  exact h

lemma hermitianFunction_sqrt_mul_self {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    hermitianFunction hP.1 Real.sqrt * hermitianFunction hP.1 Real.sqrt = P := by
  unfold hermitianFunction
  rw [conj_diagonal_mul_self (star_mul_unitary hP.1)]
  have e : (fun i => ((Real.sqrt (hP.1.eigenvalues i) ^ 2 : ℝ) : ℂ)) =
      fun i => (hP.1.eigenvalues i : ℂ) := by
    funext i
    rw [Real.sq_sqrt (hP.eigenvalues_nonneg i)]
  rw [e, ← (eq_conj_diagonal hP.1)]

lemma isHermitian_hermitianFunction {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermitianFunction hA f).IsHermitian :=
  isHermitian_conj_diagonal _ _

lemma frobeniusSq_hermitianFunction_sub_le {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {f : ℝ → ℝ} (hf : ∀ s t, |f s - f t| ≤ |s - t|) :
    frobeniusSq (hermitianFunction hA f - hermitianFunction hB f) ≤ frobeniusSq (A - B) := by
  unfold hermitianFunction
  conv_rhs => rw [(eq_conj_diagonal hA), (eq_conj_diagonal hB)]
  exact frobeniusSq_conj_diagonal_comp_sub_le (star_mul_unitary hA) (unitary_mul_star hA)
    (star_mul_unitary hB) (unitary_mul_star hB) _ _ hf

end Hermitian

section Dilation

variable {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

def dilation (X : Matrix m p ℂ) : Matrix (m ⊕ p) (m ⊕ p) ℂ := fromBlocks 0 X Xᴴ 0

omit [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] in
lemma isHermitian_dilation (X : Matrix m p ℂ) : (dilation X).IsHermitian := by
  rw [IsHermitian, dilation, fromBlocks_conjTranspose, conjTranspose_conjTranspose,
    conjTranspose_zero, conjTranspose_zero]

lemma dilation_mul_self (X : Matrix m p ℂ) :
    dilation X * dilation X = fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
  rw [dilation, fromBlocks_multiply]
  simp

omit [DecidableEq m] [DecidableEq p] in
lemma frobeniusSq_zero : frobeniusSq (0 : Matrix m p ℂ) = 0 := by
  simp [frobeniusSq]

omit [DecidableEq m] [DecidableEq p] in
lemma frobeniusSq_fromBlocks (A : Matrix m m ℂ) (B : Matrix m p ℂ) (C : Matrix p m ℂ)
    (D : Matrix p p ℂ) :
    frobeniusSq (fromBlocks A B C D) =
      frobeniusSq A + frobeniusSq B + frobeniusSq C + frobeniusSq D := by
  unfold frobeniusSq
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, sum_add_distrib]
  ring

omit [DecidableEq m] [DecidableEq p] in
lemma frobeniusSq_conjTranspose (X : Matrix m p ℂ) : frobeniusSq Xᴴ = frobeniusSq X := by
  unfold frobeniusSq
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.normSq_conj]

omit [DecidableEq m] [DecidableEq p] in
lemma frobeniusSq_dilation_sub (X Y : Matrix m p ℂ) :
    frobeniusSq (dilation X - dilation Y) = 2 * frobeniusSq (X - Y) := by
  have e : dilation X - dilation Y = fromBlocks 0 (X - Y) (X - Y)ᴴ 0 := by
    ext (i | i) (j | j) <;> simp [dilation]
  rw [e, frobeniusSq_fromBlocks, frobeniusSq_conjTranspose, frobeniusSq_zero, frobeniusSq_zero]
  ring

omit [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] in
lemma star_fromBlocks_zero_zero (A : Matrix m m ℂ) (D : Matrix p p ℂ) :
    star (fromBlocks A 0 0 D) = fromBlocks (star A) 0 0 (star D) := by
  rw [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
    star_eq_conjTranspose A, star_eq_conjTranspose D]

lemma hermitianFunction_abs_dilation (X : Matrix m p ℂ) :
    hermitianFunction (isHermitian_dilation X) abs =
      fromBlocks (hermitianFunction (posSemidef_self_mul_conjTranspose X).1 Real.sqrt) 0 0
        (hermitianFunction (posSemidef_conjTranspose_mul_self X).1 Real.sqrt) := by
  have hH := isHermitian_dilation X
  have hP := posSemidef_self_mul_conjTranspose X
  have hQ := posSemidef_conjTranspose_mul_self X
  have hS : (dilation X * dilation X).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, hH.eq]
  have h1 : hermitianFunction hS Real.sqrt = hermitianFunction hH abs := by
    refine hermitianFunction_sqrt_eq hS (star_mul_unitary hH) (unitary_mul_star hH)
      (r := fun i => |hH.eigenvalues i|) (fun i => abs_nonneg _) rfl ?_
    rw [mul_self_eq_conj_diagonal hH]
    unfold hermitianFunction
    rw [conj_diagonal_mul_self (star_mul_unitary hH)]
    simp only [sq_abs]
  obtain ⟨V, hV⟩ : ∃ V : Matrix (m ⊕ p) (m ⊕ p) ℂ, V =
      fromBlocks (hP.1.eigenvectorUnitary : Matrix m m ℂ) 0 0
        (hQ.1.eigenvectorUnitary : Matrix p p ℂ) := ⟨_, rfl⟩
  have hVs : star V = fromBlocks (star (hP.1.eigenvectorUnitary : Matrix m m ℂ)) 0 0
      (star (hQ.1.eigenvectorUnitary : Matrix p p ℂ)) := by
    rw [hV, star_fromBlocks_zero_zero]
  have hV1 : star V * V = 1 := by
    rw [hVs, hV, fromBlocks_multiply]
    rw [(star_mul_unitary hP.1), (star_mul_unitary hQ.1)]
    simp
  have hV2 : V * star V = 1 := by
    rw [hVs, hV, fromBlocks_multiply]
    rw [(unitary_mul_star hP.1), (unitary_mul_star hQ.1)]
    simp
  obtain ⟨r, hr⟩ : ∃ r : m ⊕ p → ℝ, r = Sum.elim (fun i => Real.sqrt (hP.1.eigenvalues i))
      (fun j => Real.sqrt (hQ.1.eigenvalues j)) := ⟨_, rfl⟩
  have hR : fromBlocks (hermitianFunction hP.1 Real.sqrt) 0 0
      (hermitianFunction hQ.1 Real.sqrt) = V * diagonal (fun x => (r x : ℂ)) * star V := by
    have hd : diagonal (fun x => (r x : ℂ)) =
        fromBlocks (diagonal fun i => (Real.sqrt (hP.1.eigenvalues i) : ℂ)) 0 0
          (diagonal fun j => (Real.sqrt (hQ.1.eigenvalues j) : ℂ)) := by
      rw [fromBlocks_diagonal, hr]
      congr 1
      funext x
      cases x <;> rfl
    rw [hd, hVs, hV, fromBlocks_multiply, fromBlocks_multiply]
    simp [hermitianFunction]
  have h2 : hermitianFunction hS Real.sqrt = fromBlocks (hermitianFunction hP.1 Real.sqrt) 0 0
      (hermitianFunction hQ.1 Real.sqrt) := by
    refine hermitianFunction_sqrt_eq hS hV1 hV2 ?_ hR ?_
    · intro x
      rw [hr]
      cases x <;> exact Real.sqrt_nonneg _
    · rw [dilation_mul_self, fromBlocks_multiply, hermitianFunction_sqrt_mul_self hP,
        hermitianFunction_sqrt_mul_self hQ]
      simp
  exact h1.symm.trans h2

lemma frobeniusSq_sqrt_sub_le (X Y : Matrix m p ℂ) :
    frobeniusSq (hermitianFunction (posSemidef_self_mul_conjTranspose X).1 Real.sqrt -
        hermitianFunction (posSemidef_self_mul_conjTranspose Y).1 Real.sqrt) ≤
      2 * frobeniusSq (X - Y) := by
  have h := frobeniusSq_hermitianFunction_sub_le (isHermitian_dilation X)
    (isHermitian_dilation Y) (f := abs) fun s t => abs_abs_sub_abs_le_abs_sub s t
  rw [hermitianFunction_abs_dilation, hermitianFunction_abs_dilation,
    frobeniusSq_dilation_sub] at h
  have e : ∀ (A A' : Matrix m m ℂ) (D D' : Matrix p p ℂ),
      fromBlocks A 0 0 D - fromBlocks A' 0 0 D' = fromBlocks (A - A') 0 0 (D - D') := by
    intro A A' D D'
    ext (i | i) (j | j) <;> simp
  rw [e, frobeniusSq_fromBlocks, frobeniusSq_zero, frobeniusSq_zero] at h
  have := frobeniusSq_nonneg (hermitianFunction (posSemidef_conjTranspose_mul_self X).1 Real.sqrt -
    hermitianFunction (posSemidef_conjTranspose_mul_self Y).1 Real.sqrt)
  linarith

end Dilation

end B0156
