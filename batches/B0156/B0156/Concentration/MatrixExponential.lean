module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import B0156.Basic.Loewner

@[expose] public section

namespace B0156

open Matrix Finset NormedSpace
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma conj_diagonal_le (U : Matrix ι ι ℂ) {d e : ι → ℝ} (h : ∀ i, d i ≤ e i) :
    U * diagonal (fun i => (d i : ℂ)) * star U ≤ U * diagonal (fun i => (e i : ℂ)) * star U := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub, star_eq_conjTranspose]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [posSemidef_diagonal_iff]
  intro i
  show (0 : ℂ) ≤ (e i : ℂ) - (d i : ℂ)
  rw [← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h i))

lemma posSemidef_conj_diagonal (U : Matrix ι ι ℂ) {d : ι → ℝ} (h : ∀ i, 0 ≤ d i) :
    (U * diagonal (fun i => (d i : ℂ)) * star U).PosSemidef := by
  rw [star_eq_conjTranspose]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [posSemidef_diagonal_iff]
  exact fun i => Complex.zero_le_real.mpr (h i)

lemma trace_conj_diagonal {U : Matrix ι ι ℂ} (hU : star U * U = 1) (d : ι → ℂ) :
    (U * diagonal d * star U).trace = ∑ i, d i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]

lemma smul_one_eq_conj_diagonal {U : Matrix ι ι ℂ} (hU : U * star U = 1) (t : ℝ) :
    (t : ℂ) • (1 : Matrix ι ι ℂ) = U * diagonal (fun _ => (t : ℂ)) * star U := by
  rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]

lemma conj_diagonal_one_add_smul {U : Matrix ι ι ℂ} (hU : U * star U = 1) (r : ℝ)
    (d : ι → ℝ) :
    U * diagonal (fun i => ((1 + r * d i : ℝ) : ℂ)) * star U =
      1 + (r : ℂ) • (U * diagonal (fun i => (d i : ℂ)) * star U) := by
  have e : diagonal (fun i => ((1 + r * d i : ℝ) : ℂ)) =
      1 + (r : ℂ) • diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul]

end B0156

namespace B0156

open Matrix Finset NormedSpace
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
include hA

lemma unitary_mul_star : (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
    star (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2

lemma star_mul_unitary : star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
    (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2

lemma eq_conj_diagonal :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

lemma exp_smul_eq (θ : ℝ) :
    NormedSpace.exp (θ • A) = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (Real.exp (θ * hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set U := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U * star U = 1 := (unitary_mul_star hA)
  have hU' : star U * U = 1 := (star_mul_unitary hA)
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hU'
  have hunit : IsUnit U := ⟨⟨U, star U, hU, hU'⟩, rfl⟩
  have e : θ • A = U * diagonal (fun i => ((θ * hA.eigenvalues i : ℝ) : ℂ)) * U⁻¹ := by
    have hd : diagonal (fun i => ((θ * hA.eigenvalues i : ℝ) : ℂ)) =
        θ • diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [Complex.real_smul]
      · simp [h]
    rw [hd, hinv, Matrix.mul_smul, Matrix.smul_mul, ← (eq_conj_diagonal hA)]
  rw [e, exp_conj U _ hunit, exp_diagonal, hinv]
  congr 3
  funext i
  have h := map_exp (Pi.evalRingHom (fun _ : ι => ℂ) i) (continuous_apply i)
    (fun j => ((θ * hA.eigenvalues j : ℝ) : ℂ))
  simp only [Pi.evalRingHom_apply] at h
  rw [h, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

lemma posSemidef_exp_smul (θ : ℝ) : (NormedSpace.exp (θ • A)).PosSemidef := by
  rw [(exp_smul_eq hA) θ]
  exact posSemidef_conj_diagonal _ fun i => (Real.exp_pos _).le

lemma trace_exp_smul (θ : ℝ) :
    (NormedSpace.exp (θ • A)).trace = ∑ i, (Real.exp (θ * hA.eigenvalues i) : ℂ) := by
  rw [(exp_smul_eq hA) θ, trace_conj_diagonal (star_mul_unitary hA)]

lemma le_smul_one_of_re_trace_exp_le {θ t : ℝ} (hθ : 0 < θ)
    (h : (NormedSpace.exp (θ • A)).trace.re ≤ Real.exp (θ * t)) : A ≤ (t : ℂ) • 1 := by
  have hi : ∀ i, hA.eigenvalues i ≤ t := by
    intro i
    have h1 : Real.exp (θ * hA.eigenvalues i) ≤ Real.exp (θ * t) := by
      refine le_trans ?_ h
      rw [(trace_exp_smul hA), Complex.re_sum]
      simp only [Complex.ofReal_re]
      exact single_le_sum (f := fun j => Real.exp (θ * hA.eigenvalues j))
        (fun j _ => (Real.exp_pos _).le) (mem_univ i)
    have h2 := Real.exp_le_exp.mp h1
    by_contra hc
    push Not at hc
    nlinarith
  calc A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := (eq_conj_diagonal hA)
    _ ≤ (hA.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun _ => (t : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := conj_diagonal_le _ (e := fun _ => t) hi
    _ = (t : ℂ) • 1 := (smul_one_eq_conj_diagonal (unitary_mul_star hA) t).symm

lemma smul_one_le_of_re_trace_exp_le {θ t : ℝ} (hθ : 0 < θ)
    (h : (NormedSpace.exp ((-θ) • A)).trace.re ≤ Real.exp (-(θ * t))) :
    (t : ℂ) • 1 ≤ A := by
  have h' : (NormedSpace.exp (θ • (-A))).trace.re ≤ Real.exp (θ * (-t)) := by
    rw [smul_neg, ← neg_smul, mul_neg]
    exact h
  have := (le_smul_one_of_re_trace_exp_le hA.neg) hθ h'
  rw [Complex.ofReal_neg, neg_smul] at this
  exact neg_le_neg_iff.mp this

end B0156

namespace B0156

open Matrix Finset NormedSpace
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma exp_mul_le_chord {κ y θ : ℝ} (hκ : 0 < κ) (hy0 : 0 ≤ y) (hyκ : y ≤ κ) :
    Real.exp (θ * y) ≤ 1 + (Real.exp (θ * κ) - 1) / κ * y := by
  have ha : 0 ≤ 1 - y / κ := by
    rw [sub_nonneg, div_le_one hκ]
    exact hyκ
  have hb : 0 ≤ y / κ := div_nonneg hy0 hκ.le
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (θ * κ)) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have e1 : y / κ * (θ * κ) = θ * y := by
    field_simp
  have e2 : 1 - y / κ + y / κ * Real.exp (θ * κ) =
      1 + (Real.exp (θ * κ) - 1) / κ * y := by
    field_simp
    ring
  rw [e1] at h
  linarith

lemma exp_smul_le_one_add {Y : Matrix ι ι ℂ} (hY : Y.PosSemidef) {κ : ℝ} (hκ : 0 < κ)
    (hYκ : Y ≤ (κ : ℂ) • 1) (θ : ℝ) :
    exp (θ • Y) ≤ 1 + (((Real.exp (θ * κ) - 1) / κ : ℝ) : ℂ) • Y := by
  have hev : ∀ i, 0 ≤ hY.1.eigenvalues i ∧ hY.1.eigenvalues i ≤ κ := by
    intro i
    refine ⟨hY.eigenvalues_nonneg i, le_of_le_smul_one_of_eigen hYκ
      ((WithLp.ofLp_eq_zero 2).ne.2 (hY.1.eigenvectorBasis.orthonormal.ne_zero i)) ?_⟩
    rw [hY.1.mulVec_eigenvectorBasis i]
    ext j
    simp [Complex.real_smul]
  calc exp (θ • Y) = (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => (Real.exp (θ * hY.1.eigenvalues i) : ℂ)) *
        star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) := (exp_smul_eq hY.1) θ
    _ ≤ (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i =>
          ((1 + (Real.exp (θ * κ) - 1) / κ * hY.1.eigenvalues i : ℝ) : ℂ)) *
        star (hY.1.eigenvectorUnitary : Matrix ι ι ℂ) :=
      conj_diagonal_le _ fun i => exp_mul_le_chord hκ (hev i).1 (hev i).2
    _ = 1 + (((Real.exp (θ * κ) - 1) / κ : ℝ) : ℂ) • Y := by
      rw [conj_diagonal_one_add_smul (unitary_mul_star hY.1), ← (eq_conj_diagonal hY.1)]

lemma re_trace_mul_nonneg {P R : Matrix ι ι ℂ} (hP : P.PosSemidef) (hR : R.PosSemidef) :
    0 ≤ (P * R).trace.re := by
  have e := (eq_conj_diagonal hP.1)
  set U := (hP.1.eigenvectorUnitary : Matrix ι ι ℂ)
  have hX : (star U * R * U).PosSemidef := by
    rw [star_eq_conjTranspose]
    exact hR.conjTranspose_mul_mul_same U
  have h2 : (P * R).trace =
      (diagonal (fun i => (hP.1.eigenvalues i : ℂ)) * (star U * R * U)).trace := by
    have h3 : (P * R).trace =
        (U * diagonal (fun i => (hP.1.eigenvalues i : ℂ)) * star U * R).trace := by
      rw [← e]
    rw [h3]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h2, trace, Complex.re_sum]
  refine sum_nonneg fun i _ => ?_
  rw [diag_apply, diagonal_mul, Complex.re_ofReal_mul]
  exact mul_nonneg (hP.eigenvalues_nonneg i) (Complex.le_def.mp (hX.diag_nonneg (i := i))).1

lemma re_trace_mul_le {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) {ρ : ℝ}
    (hQ : Q ≤ (ρ : ℂ) • 1) : (P * Q).trace.re ≤ ρ * P.trace.re := by
  have h := re_trace_mul_nonneg hP (Matrix.le_iff.mp hQ)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, Complex.sub_re,
    smul_eq_mul, Complex.re_ofReal_mul] at h
  linarith

end B0156
