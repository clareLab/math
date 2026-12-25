module

public import B0110.Spectral
public import B0042.Commutator

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Reality

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem isHermitian_tensorOne (S : Finset κ) {A : Matrix (IdxIn d S) (IdxIn d S) ℂ}
    (hA : A.IsHermitian) : (tensorOne S A).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, tensorOne]
  by_cases h : projOut S x = projOut S y
  · rw [ite_eq_left h.symm, ite_eq_left h, ← conjTranspose_apply, hA.eq]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

theorem isHermitian_reducedMatrix' (S : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.IsHermitian) : (reducedMatrix S ρ).IsHermitian := by
  ext u u'
  simp only [conjTranspose_apply, reducedMatrix, star_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← conjTranspose_apply, hρ.eq]

theorem re_trace_commutator_mul {W : Type} [Fintype W] {A B ρ : Matrix W W ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hρ : ρ.IsHermitian) :
    ((A * ρ - ρ * A) * B).trace.re = 0 := by
  have h : star ((A * ρ - ρ * A) * B).trace = -((A * ρ - ρ * A) * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_mul, hA.eq, hB.eq, hρ.eq, trace_mul_comm, ← trace_neg]
    congr 1
    rw [← neg_mul, neg_sub]
  have h2 := congrArg Complex.re h
  rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
  linarith

theorem mixedModularCommutator_im (X Y : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.IsHermitian) : (mixedModularCommutator X Y ρ).im = 0 := by
  have hA := isHermitian_tensorOne X
    (isHermitian_matrixFunction_ofReal Real.log (reducedMatrix X ρ))
  have hB := isHermitian_tensorOne Y
    (isHermitian_matrixFunction_ofReal Real.log (reducedMatrix Y ρ))
  have h := re_trace_commutator_mul hA hB hρ
  unfold mixedModularCommutator matrixLog
  rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, h]
  ring

end Reality

end

end B0110
