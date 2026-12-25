module

public import B0118.Comparison.Averaging

@[expose] public section

namespace B0118

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {n p : ℕ}

theorem swapOperator_mulVec (i j : Fin n) (ψ : (Fin n → Fin p) → ℂ) (c : Fin n → Fin p) :
    (swapOperator p i j *ᵥ ψ) c = ψ (c ∘ Equiv.swap i j) := by
  simp [swapOperator, mulVec, dotProduct]

theorem swapOperator_conjTranspose (i j : Fin n) : (swapOperator p i j)ᴴ = swapOperator p i j := by
  ext c c'
  have hiff : c = c' ∘ Equiv.swap i j ↔ c' = c ∘ Equiv.swap i j := by
    constructor
    · rintro rfl
      funext x
      simp
    · rintro rfl
      funext x
      simp
  rw [conjTranspose_apply]
  unfold swapOperator
  by_cases h : c' = c ∘ Equiv.swap i j
  · simp only [eq_true (hiff.2 h), eq_true h, ite_true, star_one]
  · simp only [eq_false (fun h' => h (hiff.1 h')), eq_false h, ite_false, star_zero]

theorem quadraticForm_one_sub_swapOperator (i j : Fin n) (ψ : (Fin n → Fin p) → ℂ) :
    star ψ ⬝ᵥ ((1 - swapOperator p i j) *ᵥ ψ) = ((swapEnergy p ψ i j : ℝ) : ℂ) := by
  have e : star ψ ⬝ᵥ ((1 - swapOperator p i j) *ᵥ ψ) =
      ∑ c, star (ψ c) * (ψ c - ψ (c ∘ Equiv.swap i j)) := by
    simp only [sub_mulVec, one_mulVec, dotProduct, Pi.sub_apply, Pi.star_apply,
      swapOperator_mulVec]
  rw [e]
  have h1 : (correlation ψ (Equiv.swap i j)).im = 0 := by
    have h := congrArg Complex.im (correlation_inv ψ (Equiv.swap i j))
    rw [Equiv.swap_inv, Complex.star_def, Complex.conj_im] at h
    linarith
  have h2 : ∀ c, (star (ψ c) * ψ c).im = 0 := fun c => by
    rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have e2 : ∑ c, star (ψ c) * (ψ c - ψ (c ∘ Equiv.swap i j)) =
      ∑ c, star (ψ c) * ψ c - correlation ψ (Equiv.swap i j) := by
    simp only [correlation, mul_sub, Finset.sum_sub_distrib]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    rfl
  · rw [Complex.ofReal_im, e2, Complex.sub_im, Complex.im_sum, h1]
    simp only [h2, Finset.sum_const_zero, sub_zero]

theorem quadraticForm_quantumCutHamiltonian (u : Matrix (Fin n) (Fin n) ℝ)
    (ψ : (Fin n → Fin p) → ℂ) :
    star ψ ⬝ᵥ (quantumCutHamiltonian p u *ᵥ ψ) = ((interchangeEnergy p u ψ : ℝ) : ℂ) := by
  unfold quantumCutHamiltonian interchangeEnergy
  rw [sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, quadraticForm_one_sub_swapOperator,
      Complex.ofReal_mul]
  · simp

theorem isHermitian_quantumCutHamiltonian (u : Matrix (Fin n) (Fin n) ℝ) :
    (quantumCutHamiltonian p u).IsHermitian := by
  unfold quantumCutHamiltonian
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, swapOperator_conjTranspose,
      Complex.star_def, Complex.conj_ofReal]
  · simp

theorem posSemidef_quantumCutHamiltonian (u : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ ψ : (Fin n → Fin p) → ℂ, 0 ≤ interchangeEnergy p u ψ) :
    (quantumCutHamiltonian p u).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_quantumCutHamiltonian u) fun ψ => ?_
  rw [quadraticForm_quantumCutHamiltonian]
  exact Complex.zero_le_real.mpr (h ψ)

theorem quantumCutHamiltonian_sub_smul (a : ℝ) (v w : Matrix (Fin n) (Fin n) ℝ) :
    quantumCutHamiltonian p v - ((a : ℝ) : ℂ) • quantumCutHamiltonian p w =
      quantumCutHamiltonian p (v - a • w) := by
  unfold quantumCutHamiltonian
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [smul_smul, ← sub_smul]
    congr 1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp

theorem smul_quantumCutHamiltonian_sub (a : ℝ) (v w : Matrix (Fin n) (Fin n) ℝ) :
    ((a : ℝ) : ℂ) • quantumCutHamiltonian p w - quantumCutHamiltonian p v =
      quantumCutHamiltonian p (a • w - v) := by
  unfold quantumCutHamiltonian
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [smul_smul, ← sub_smul]
    congr 1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp

end

end B0118
