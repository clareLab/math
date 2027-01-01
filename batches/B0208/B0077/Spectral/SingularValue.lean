module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Basis

@[expose] public section

namespace B0077

open Matrix InnerProductSpace
open scoped ComplexOrder

variable {q : ℕ}

theorem exists_unitary_mul_diagonal (C : Matrix (Fin q) (Fin q) ℂ) (s : Fin q → ℝ)
    (hs : ∀ k, 0 ≤ s k) (hC : Cᴴ * C = diagonal (fun k => ((s k ^ 2 : ℝ) : ℂ))) :
    ∃ A ∈ unitaryGroup (Fin q) ℂ, C = A * diagonal (fun k => (s k : ℂ)) := by
  let f : Fin q → EuclideanSpace ℂ (Fin q) := fun k => WithLp.toLp 2 (fun i => C i k)
  have hinner : ∀ k l, inner ℂ (f k) (f l) = (Cᴴ * C) k l := by
    intro k l
    simp only [f, EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply,
      conjTranspose_apply, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hf : Pairwise fun k l => inner ℂ (f k) (f l) = 0 := fun k l hkl => by
    show inner ℂ (f k) (f l) = 0
    rw [hinner, hC, diagonal_apply_ne _ hkl]
  have hnorm : ∀ k, ‖f k‖ = s k := by
    intro k
    have h2 : ‖f k‖ ^ 2 = s k ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner, hC, diagonal_apply_eq]
      simp only [RCLike.re_to_complex]
      norm_cast
    nlinarith [norm_nonneg (f k), hs k]
  have h : Module.finrank ℂ (EuclideanSpace ℂ (Fin q)) = Fintype.card (Fin q) := by simp
  let b := gramSchmidtOrthonormalBasis h f
  let e := EuclideanSpace.basisFun (Fin q) ℂ
  refine ⟨e.toBasis.toMatrix b, e.toMatrix_orthonormalBasis_mem_unitary b, ?_⟩
  ext i k
  rw [mul_diagonal]
  have hb : e.toBasis.toMatrix b i k = b k i := by
    simp [Module.Basis.toMatrix_apply, e]
  rw [hb]
  by_cases hk : f k = 0
  · have hC0 : C i k = 0 := by
      have := congrArg (fun v : EuclideanSpace ℂ (Fin q) => v i) hk
      simpa [f] using this
    have hs0 : s k = 0 := by rw [← hnorm k, hk, norm_zero]
    rw [hC0, hs0]
    simp
  · have hs0 : (s k : ℂ) ≠ 0 := by
      rw [← hnorm k]
      exact_mod_cast norm_ne_zero_iff.mpr hk
    rw [show b k = gramSchmidtOrthonormalBasis h f k from rfl,
      gramSchmidtOrthonormalBasis_apply_of_orthogonal h hf hk, hnorm k]
    change C i k = (s k : ℂ)⁻¹ * C i k * (s k : ℂ)
    rw [mul_comm _ (C i k), mul_assoc, inv_mul_cancel₀ hs0, mul_one]

theorem exists_singularValueDecomposition (W : Matrix (Fin q) (Fin q) ℂ) :
    ∃ A ∈ unitaryGroup (Fin q) ℂ, ∃ B ∈ unitaryGroup (Fin q) ℂ, ∃ s : Fin q → ℝ,
      (∀ k, 0 ≤ s k) ∧ ∑ k, s k ^ 2 = ∑ i, ∑ j, ‖W i j‖ ^ 2 ∧
        W = A * diagonal (fun k => (s k : ℂ)) * Bᴴ := by
  have hP := posSemidef_conjTranspose_mul_self W
  set B : Matrix (Fin q) (Fin q) ℂ := (hP.1.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)
    with hBdef
  have hB : B ∈ unitaryGroup (Fin q) ℂ := hP.1.eigenvectorUnitary.2
  have hdiag : Bᴴ * (Wᴴ * W) * B = diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
    have := hP.1.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose, hBdef] using this
  have hev : ∀ k, 0 ≤ hP.1.eigenvalues k := hP.eigenvalues_nonneg
  let s : Fin q → ℝ := fun k => Real.sqrt (hP.1.eigenvalues k)
  have hs : ∀ k, 0 ≤ s k := fun k => Real.sqrt_nonneg _
  have hBB : B * Bᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp hB
    rwa [star_eq_conjTranspose] at this
  obtain ⟨A, hA, hC⟩ := exists_unitary_mul_diagonal (W * B) s hs (by
    rw [conjTranspose_mul, show Bᴴ * Wᴴ * (W * B) = Bᴴ * (Wᴴ * W) * B by
      simp only [Matrix.mul_assoc], hdiag]
    congr 1
    funext k
    simp only [Function.comp_apply, s, Real.sq_sqrt (hev k)]
    rfl)
  refine ⟨A, hA, B, hB, s, hs, ?_, ?_⟩
  · have htr : ∑ k, s k ^ 2 = (Wᴴ * W).trace.re := by
      rw [hP.1.trace_eq_sum_eigenvalues, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [s, Real.sq_sqrt (hev k)]
    rw [htr, Matrix.trace, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  · rw [← hC, Matrix.mul_assoc, hBB, Matrix.mul_one]

theorem diagonal_mem_unitaryGroup {z : Fin q → ℂ} (hz : ∀ k, ‖z k‖ = 1) :
    diagonal z ∈ unitaryGroup (Fin q) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext k
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz k]
  simp

theorem exists_two_unitary_average {A B : Matrix (Fin q) (Fin q) ℂ}
    (hA : A ∈ unitaryGroup (Fin q) ℂ) (hB : B ∈ unitaryGroup (Fin q) ℂ) {s : Fin q → ℝ}
    {t : ℝ} (ht : 0 < t) (hs0 : ∀ k, 0 ≤ s k) (hst : ∀ k, s k ≤ t) :
    ∃ V : Fin 2 → Matrix (Fin q) (Fin q) ℂ, (∀ c, V c ∈ unitaryGroup (Fin q) ℂ) ∧
      A * diagonal (fun k => (s k : ℂ)) * Bᴴ = ((t / 2 : ℝ) : ℂ) • ∑ c, V c := by
  let a : Fin q → ℝ := fun k => s k / t
  let b : Fin q → ℝ := fun k => Real.sqrt (1 - a k ^ 2)
  have ha0 : ∀ k, 0 ≤ a k := fun k => div_nonneg (hs0 k) ht.le
  have ha1 : ∀ k, a k ≤ 1 := fun k => (div_le_one ht).mpr (hst k)
  have hab : ∀ k, a k ^ 2 + b k ^ 2 = 1 := fun k => by
    have : a k ^ 2 ≤ 1 := by nlinarith [ha0 k, ha1 k]
    simp only [b, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - a k ^ 2)]
    ring
  let z : Fin 2 → Fin q → ℂ := fun c k => ⟨a k, if c = 0 then b k else -b k⟩
  have hz : ∀ c k, ‖z c k‖ = 1 := fun c k => by
    have h2 : a k * a k + (if c = 0 then b k else -b k) * (if c = 0 then b k else -b k) = 1 := by
      split_ifs <;> nlinarith [hab k]
    have h3 : ‖z c k‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [z, Complex.normSq_mk]
      exact h2
    nlinarith [norm_nonneg (z c k)]
  have hB' : Bᴴ ∈ unitaryGroup (Fin q) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    have := mem_unitaryGroup_iff'.mp hB
    rwa [star_eq_conjTranspose] at this
  refine ⟨fun c => A * diagonal (z c) * Bᴴ, fun c =>
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hA (diagonal_mem_unitaryGroup (hz c))) hB', ?_⟩
  have hD : diagonal (fun k => (s k : ℂ)) =
      ((t / 2 : ℝ) : ℂ) • (diagonal (z 0) + diagonal (z 1)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [diagonal_apply_eq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      apply Complex.ext
      · simp only [z, a, Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.ofReal_im,
          Complex.add_im, zero_mul, sub_zero]
        field_simp
        ring
      · simp [z]
    · simp [diagonal_apply_ne _ h]
  rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Fin.sum_univ_two]

end B0077
