module

public import B0189.Petz.ProjectionOverlap

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open Module
open scoped InnerProductSpace

variable {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℂ}

theorem re_inner_eq_sum_eigenvalues (hA : A.IsHermitian) (z : EuclideanSpace ℂ (Fin d)) :
    (⟪z, toEuclideanCLM (𝕜 := ℂ) A z⟫_ℂ).re =
      ∑ i, hA.eigenvalues i * ‖⟪hA.eigenvectorBasis i, z⟫_ℂ‖ ^ 2 := by
  rw [← hA.eigenvectorBasis.sum_inner_mul_inner, Complex.re_sum]
  have hsa := hA.isSelfAdjoint.map (toEuclideanCLM (𝕜 := ℂ))
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := ContinuousLinearMap.adjoint_inner_right (toEuclideanCLM (𝕜 := ℂ) A)
    (hA.eigenvectorBasis i) z
  rw [hsa.adjoint_eq] at he
  rw [he,
    toEuclideanCLM_eigenvectorBasis hA, inner_smul_left, Complex.conj_ofReal,
    ← inner_conj_symm z (hA.eigenvectorBasis i), mul_left_comm, Complex.conj_mul']
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem re_inner_le_of_posSemidef_sub (h : (T - A).PosSemidef) (z : EuclideanSpace ℂ (Fin d)) :
    (⟪z, toEuclideanCLM (𝕜 := ℂ) A z⟫_ℂ).re ≤ (⟪z, toEuclideanCLM (𝕜 := ℂ) T z⟫_ℂ).re := by
  have hn : 0 ≤ (⟪z, toEuclideanCLM (𝕜 := ℂ) (T - A) z⟫_ℂ).re := by
    rw [re_inner_eq_sum_eigenvalues h.1]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h.eigenvalues_nonneg i) (sq_nonneg _)
  rwa [map_sub, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] at hn

theorem bound_projection_eigenSpan (hA : A.PosSemidef) (p : Fin d → Prop) [DecidablePred p]
    {s : ℝ} (hs : ∀ i, p i → s ≤ hA.1.eigenvalues i) (z : EuclideanSpace ℂ (Fin d)) :
    s * ‖(eigenSpan hA.1 p).starProjection z‖ ^ 2 ≤
      (⟪z, toEuclideanCLM (𝕜 := ℂ) A z⟫_ℂ).re := by
  let U := eigenSpan hA.1 p
  let e := hA.1.eigenvectorBasis
  rw [re_inner_eq_sum_eigenvalues hA.1, ← e.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : p i
  · have hmem : e i ∈ U := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have he := Submodule.starProjection_inner_eq_zero z _ hmem
    rw [inner_sub_left, sub_eq_zero] at he
    rw [norm_inner_symm, ← he, norm_inner_symm]
    exact mul_le_mul_of_nonneg_right (hs i hi) (sq_nonneg _)
  · have hle : U ≤ (ℂ ∙ e i)ᗮ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact e.orthonormal.2 fun hij => hi (hij.symm ▸ j.2)
    have he := Submodule.mem_orthogonal_singleton_iff_inner_right.1
      (hle (U.starProjection_apply_mem z))
    rw [he, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (hA.eigenvalues_nonneg i) (sq_nonneg _)

theorem bound_orthogonal_eigenSpan (hT : T.PosSemidef) (p : Fin d → Prop) [DecidablePred p]
    {s : ℝ} (hs : ∀ i, ¬ p i → hT.1.eigenvalues i ≤ s)
    (z : EuclideanSpace ℂ (Fin d)) (hz : z ∈ (eigenSpan hT.1 p)ᗮ) :
    (⟪z, toEuclideanCLM (𝕜 := ℂ) T z⟫_ℂ).re ≤ s * ‖z‖ ^ 2 := by
  rw [re_inner_eq_sum_eigenvalues hT.1, ← hT.1.eigenvectorBasis.sum_sq_norm_inner_right,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : p i
  · have hmem : hT.1.eigenvectorBasis i ∈ eigenSpan hT.1 p :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    rw [Submodule.mem_orthogonal _ _ |>.mp hz _ hmem]
    simp
  · exact mul_le_mul_of_nonneg_right (hs i hi) (sq_nonneg _)

def spectralSubspace (hA : A.IsHermitian) (q s : ℝ) :=
  eigenSpan hA (fun i => s ≤ hA.eigenvalues i ^ q)

theorem norm_starProjection_spectralSubspace (hA : A.PosSemidef) (hT : T.PosSemidef)
    (h : (T - A).PosSemidef) {q s b : ℝ} (hq : 0 < q) (hs : 0 < s) (hb : 0 ≤ b)
    (z : EuclideanSpace ℂ (Fin d)) (hz : z ∈ (spectralSubspace hT.1 q ((b ^ 2) ^ q * s))ᗮ) :
    ‖(spectralSubspace hA.1 q s).starProjection z‖ ≤ b * ‖z‖ := by
  have h1 : s ^ q⁻¹ * ‖(spectralSubspace hA.1 q s).starProjection z‖ ^ 2 ≤
      (⟪z, toEuclideanCLM (𝕜 := ℂ) A z⟫_ℂ).re := by
    refine bound_projection_eigenSpan hA _ (fun i hi => ?_) z
    have h2 := Real.rpow_le_rpow hs.le hi (inv_pos.2 hq).le
    rwa [Real.rpow_rpow_inv (hA.eigenvalues_nonneg i) hq.ne'] at h2
  have h2 : (⟪z, toEuclideanCLM (𝕜 := ℂ) T z⟫_ℂ).re ≤ b ^ 2 * s ^ q⁻¹ * ‖z‖ ^ 2 := by
    refine bound_orthogonal_eigenSpan hT _ (fun i hi => ?_) z hz
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (hT.eigenvalues_nonneg i) q)
      (not_le.1 hi).le (inv_pos.2 hq).le
    rwa [Real.rpow_rpow_inv (hT.eigenvalues_nonneg i) hq.ne',
      Real.mul_rpow (Real.rpow_nonneg (sq_nonneg b) q) hs.le,
      Real.rpow_rpow_inv (sq_nonneg b) hq.ne'] at h3
  have h3 := h1.trans ((re_inner_le_of_posSemidef_sub h z).trans h2)
  rw [mul_comm (b ^ 2), mul_assoc] at h3
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow]
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem spectralSubspace_le_range (hA : A.PosSemidef) {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    spectralSubspace hA.1 q s ≤ LinearMap.range (toEuclideanLin A) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  have hl : hA.1.eigenvalues i ≠ 0 := by
    intro he
    rw [he, Real.zero_rpow hq.ne'] at hi
    linarith
  refine LinearMap.mem_range.2 ⟨((hA.1.eigenvalues i : ℂ))⁻¹ • hA.1.eigenvectorBasis i, ?_⟩
  change toEuclideanCLM (𝕜 := ℂ) A (_ • _) = _
  rw [map_smul, toEuclideanCLM_eigenvectorBasis, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hl), one_smul]

end B0189

end
