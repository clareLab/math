module

public import B0110.Spectral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section TensorPower

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [Fintype V] [DecidableEq ι] in
theorem prod_completeness {b : ι → V → ℂ}
    (hb : ∀ u u', ∑ j, b j u * star (b j u') = if u = u' then 1 else 0) {n : ℕ}
    (x y : Fin n → V) :
    ∑ J : Fin n → ι, (∏ k, b (J k) (x k)) * star (∏ k, b (J k) (y k)) =
      if x = y then 1 else 0 := by
  calc _ = ∑ J : Fin n → ι, ∏ k, b (J k) (x k) * star (b (J k) (y k)) := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [star_prod, Finset.prod_mul_distrib]
    _ = ∏ k, ∑ j, b j (x k) * star (b j (y k)) :=
        (Fintype.prod_sum fun k j => b j (x k) * star (b j (y k))).symm
    _ = _ := by
        simp only [hb]
        by_cases h : x = y
        · rw [ite_eq_left h]
          exact Finset.prod_eq_one fun k _ => ite_eq_left (congrFun h k)
        · rw [ite_eq_right h]
          obtain ⟨k, hk⟩ := Function.ne_iff.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

theorem isOrthonormalEigenbasis_tensorPower {ρ : Matrix V V ℂ} {b : ι → V → ℂ} {μ : ι → ℝ}
    (hb : IsOrthonormalEigenbasis ρ b μ) (n : ℕ) :
    IsOrthonormalEigenbasis (tensorPower ρ n)
      (fun (J : Fin n → ι) (x : Fin n → V) => ∏ k, b (J k) (x k))
      (fun (J : Fin n → ι) => ∏ k, μ (J k)) where
  orth J J' := prod_orthonormal b hb.orth J J'
  compl x y := prod_completeness hb.compl x y
  eigen J := by
    funext x
    have h : ∀ k, ∑ y, ρ (x k) y * b (J k) y = (μ (J k) : ℂ) * b (J k) (x k) := fun k => by
      have := congrFun (hb.eigen (J k)) (x k)
      simpa [mulVec, dotProduct] using this
    calc (tensorPower ρ n *ᵥ fun x => ∏ k, b (J k) (x k)) x
        = ∑ y : Fin n → V, ∏ k, ρ (x k) (y k) * b (J k) (y k) := by
          simp only [mulVec, dotProduct, tensorPower]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.prod_mul_distrib]
      _ = ∏ k, ∑ y, ρ (x k) y * b (J k) y :=
          (Fintype.prod_sum fun k y => ρ (x k) y * b (J k) y).symm
      _ = ∏ k, (μ (J k) : ℂ) * b (J k) (x k) := Finset.prod_congr rfl fun k _ => h k
      _ = ((∏ k, μ (J k) : ℝ) : ℂ) * ∏ k, b (J k) (x k) := by
          rw [Finset.prod_mul_distrib, Complex.ofReal_prod]

omit [Fintype V] [DecidableEq V] in
theorem isHermitian_tensorPower {ρ : Matrix V V ℂ} (hρ : ρ.IsHermitian) (n : ℕ) :
    (tensorPower ρ n).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, tensorPower, star_prod]
  exact Finset.prod_congr rfl fun k _ => by rw [← conjTranspose_apply, hρ.eq]

theorem matrixSqrt_tensorPower {ρ : Matrix V V ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    matrixSqrt (tensorPower ρ n) = tensorPower (matrixSqrt ρ) n := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hρ.isHermitian
  have hP := isOrthonormalEigenbasis_tensorPower he n
  unfold matrixSqrt
  rw [matrixFunction_eq_of_eigenbasis _ (isHermitian_tensorPower hρ.isHermitian n) hP,
    matrixFunction_eq_of_eigenbasis _ hρ.isHermitian he]
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    tensorPower]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Real.sqrt_prod _ fun k _ => hρ.eigenvalues_nonneg (J k), Complex.ofReal_prod, star_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

end TensorPower

section Polar

variable {W : Type} [Fintype W] [DecidableEq W]

theorem star_complex_ofReal (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r

omit [DecidableEq W] in
theorem star_mulVec_dotProduct (M : Matrix W W ℂ) (x y : W → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [star_mulVec, ← dotProduct_mulVec]

theorem exists_unitary_trace_mul_eq (A : Matrix W W ℂ) :
    ∃ U : Matrix W W ℂ, U * Uᴴ = 1 ∧ (A * U).trace = (matrixSqrt (A * Aᴴ)).trace := by
  have hM : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have he := isOrthonormalEigenbasis_eigenvectorBasis hM.isHermitian
  set e : W → W → ℂ := fun j => ⇑(hM.isHermitian.eigenvectorBasis j) with he_def
  set μ : W → ℝ := hM.isHermitian.eigenvalues with hμ_def
  have hμ : ∀ j, 0 ≤ μ j := hM.eigenvalues_nonneg
  have hkey : ∀ j k, star (Aᴴ *ᵥ e j) ⬝ᵥ (Aᴴ *ᵥ e k) = if j = k then (μ k : ℂ) else 0 := by
    intro j k
    rw [star_mulVec_dotProduct, conjTranspose_conjTranspose, mulVec_mulVec, he.eigen k,
      dotProduct_smul, he.orth j k, smul_eq_mul]
    split_ifs <;> simp
  set v : W → EuclideanSpace ℂ W := fun j =>
    WithLp.toLp 2 (((Real.sqrt (μ j) : ℂ)⁻¹) • (Aᴴ *ᵥ e j)) with hv_def
  set s : Set W := {j | 0 < μ j} with hs_def
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (v i.1) (v j.1) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [hv_def, WithLp.ofLp_toLp]
    rw [star_smul, smul_dotProduct, dotProduct_smul, dotProduct_comm, hkey i.1 j.1]
    have hi : 0 < μ i.1 := i.2
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, star_inv₀,
        star_complex_ofReal]
      have hs : (Real.sqrt (μ i.1) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 hi).ne'
      have hsq : (μ i.1 : ℂ) = (Real.sqrt (μ i.1) : ℂ) * (Real.sqrt (μ i.1) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hi.le]
      rw [hsq]
      field_simp
    · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      rw [ite_eq_right hij', ite_eq_right hij, smul_zero, smul_zero]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  set f : W → W → ℂ := fun j => WithLp.ofLp (b j) with hf_def
  have hforth : ∀ i j, star (f i) ⬝ᵥ f j = if i = j then 1 else 0 := by
    intro i j
    have h := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  have hfj : ∀ j, 0 < μ j → Aᴴ *ᵥ e j = (Real.sqrt (μ j) : ℂ) • f j := by
    intro j hj
    have h1 : f j = ((Real.sqrt (μ j) : ℂ)⁻¹) • (Aᴴ *ᵥ e j) := by
      simp only [hf_def, hb j hj, hv_def, WithLp.ofLp_toLp]
    have hs : (Real.sqrt (μ j) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hj).ne'
    rw [h1, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hzero : ∀ j, ¬ 0 < μ j → Aᴴ *ᵥ e j = 0 := by
    intro j hj
    have h0 : μ j = 0 := le_antisymm (not_lt.mp hj) (hμ j)
    have h1 := hkey j j
    rw [ite_eq_left rfl, h0, Complex.ofReal_zero, star_dotProduct_self_eq] at h1
    exact sqNorm_eq_zero (by exact_mod_cast h1)
  set F : Matrix W W ℂ := Matrix.of fun u j => f j u with hF_def
  set E : Matrix W W ℂ := Matrix.of fun u j => e j u with hE_def
  have hFF : Fᴴ * F = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hforth i j]
    rfl
  have hEE : Eᴴ * E = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← he.orth i j]
    rfl
  have hFF' : F * Fᴴ = 1 := mul_eq_one_comm.mp hFF
  refine ⟨F * Eᴴ, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ,
      hEE, Matrix.one_mul, hFF']
  · unfold matrixSqrt
    rw [← Matrix.mul_assoc, trace_mul_comm, trace_matrixFunction _ hM.isHermitian,
      eigenvalues_of_isHermitian hM.isHermitian]
    unfold trace
    refine Finset.sum_congr rfl fun j _ => ?_
    show (Eᴴ * (A * F)) j j = ((Real.sqrt (μ j) : ℝ) : ℂ)
    have hdiag : (Eᴴ * (A * F)) j j = star (Aᴴ *ᵥ e j) ⬝ᵥ f j := by
      rw [star_mulVec_dotProduct, conjTranspose_conjTranspose]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hE_def, hF_def, Matrix.of_apply,
        dotProduct, mulVec,
        Pi.star_apply]
    rw [hdiag]
    by_cases hj : 0 < μ j
    · rw [hfj j hj, star_smul, smul_dotProduct, hforth j j, ite_eq_left rfl, smul_eq_mul,
        mul_one, star_complex_ofReal]
    · rw [hzero j hj, star_zero, zero_dotProduct, le_antisymm (not_lt.mp hj) (hμ j),
        Real.sqrt_zero, Complex.ofReal_zero]

theorem trace_matrixSqrt_eq_ofReal {M : Matrix W W ℂ} (hM : M.IsHermitian) :
    (matrixSqrt M).trace = (((matrixSqrt M).trace.re : ℝ) : ℂ) := by
  unfold matrixSqrt
  rw [trace_matrixFunction _ hM, ← Complex.ofReal_sum, Complex.ofReal_re]

theorem exists_purification_fidelity (P : Matrix W W ℂ) {σ : Matrix W W ℂ}
    (hσ : σ.PosSemidef) :
    ∃ B : Matrix W W ℂ, B * Bᴴ = σ ∧ (Bᴴ * matrixSqrt P).trace = (fidelity P σ : ℂ) := by
  obtain ⟨U, hU, htr⟩ := exists_unitary_trace_mul_eq (matrixSqrt P * matrixSqrt σ)
  have hσs : (matrixSqrt σ)ᴴ = matrixSqrt σ := (isHermitian_matrixSqrt σ).eq
  have hPs : (matrixSqrt P)ᴴ = matrixSqrt P := (isHermitian_matrixSqrt P).eq
  have hAA : matrixSqrt P * matrixSqrt σ * (matrixSqrt P * matrixSqrt σ)ᴴ =
      matrixSqrt P * σ * matrixSqrt P := by
    rw [conjTranspose_mul, hσs, hPs, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixSqrt σ),
      matrixSqrt_mul_self hσ, ← Matrix.mul_assoc]
  rw [hAA] at htr
  have hherm : (matrixSqrt P * σ * matrixSqrt P).IsHermitian := by
    rw [← hAA]
    exact isHermitian_mul_conjTranspose_self _
  refine ⟨matrixSqrt σ * U, ?_, ?_⟩
  · rw [conjTranspose_mul, hσs, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul,
      matrixSqrt_mul_self hσ]
  · show _ = (((matrixSqrt (matrixSqrt P * σ * matrixSqrt P)).trace.re : ℝ) : ℂ)
    have h1 : (matrixSqrt σ * U)ᴴ * matrixSqrt P = (matrixSqrt P * matrixSqrt σ * U)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hσs, hPs, Matrix.mul_assoc]
    rw [h1, trace_conjTranspose, htr, trace_matrixSqrt_eq_ofReal hherm, star_complex_ofReal,
      Complex.ofReal_re]


end Polar

end

end B0110
