module

public import B0048.Main
public import B0085.Typical

@[expose] public section

namespace B0085

open Matrix Statements B0031.Statements B0048.Statements
open scoped ComplexOrder Kronecker

variable {n : ℕ}

def wordEquiv (n : ℕ) : BitTriple n × Bits n ≃ (Fin n → Word) where
  toFun p := word p.1.1 p.1.2.1 p.1.2.2 p.2
  invFun x := ((fun i => (x i).1, (fun i => (x i).2.1, fun i => (x i).2.2.1)),
    fun i => (x i).2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def stateMatrix (n : ℕ) : Matrix (BitTriple n) (Bits n) ℂ :=
  fun h d => statePow n (word h.1 h.2.1 h.2.2 d)

theorem rhoPow_eq (n : ℕ) : rhoPow n = stateMatrix n * (stateMatrix n)ᴴ := by
  ext x y
  simp [rhoPow, stateMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem posSemidef_rhoPow (n : ℕ) : (rhoPow n).PosSemidef := by
  rw [rhoPow_eq]
  exact posSemidef_self_mul_conjTranspose _

def basisZero (n : ℕ) : Bits n → ℂ := fun d => if d = 0 then 1 else 0

theorem dotProduct_submatrix_mulVec {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix α α ℂ) (u : α → ℂ) :
    star (u ∘ e.symm) ⬝ᵥ (A.submatrix e.symm e.symm *ᵥ (u ∘ e.symm)) = star u ⬝ᵥ (A *ᵥ u) := by
  simp only [dotProduct, mulVec, Function.comp_apply, Pi.star_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv e.symm _ _ fun b => ?_
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun c => rfl

theorem marginal_cut_submatrix (K : Matrix (BitTriple n × Bits n) (BitTriple n × Bits n) ℂ) :
    marginal cutAB (K.submatrix (wordEquiv n).symm (wordEquiv n).symm) =
      (Matrix.of fun x y : Bits n × Bits n => ∑ c : Bits n, ∑ d : Bits n,
        K ((x.1, (x.2, c)), d) ((y.1, (y.2, c)), d)).submatrix (pairEquiv n).symm
          (pairEquiv n).symm ∧
    marginal cutAC (K.submatrix (wordEquiv n).symm (wordEquiv n).symm) =
      (Matrix.of fun x y : Bits n × Bits n => ∑ b : Bits n, ∑ d : Bits n,
        K ((x.1, (b, x.2)), d) ((y.1, (b, y.2)), d)).submatrix (pairEquiv n).symm
          (pairEquiv n).symm := by
  refine ⟨?_, ?_⟩ <;>
  · ext p p'
    simp only [marginal, Matrix.submatrix_apply, Matrix.of_apply]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (pairSplit n) _ _ fun q => rfl

theorem tensorOne_eq (μ : Matrix (Bits n) (Bits n) ℂ) :
    tensorOne μ = (μ ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)).submatrix (pairEquiv n).symm
      (pairEquiv n).symm := by
  ext a a'
  simp only [tensorOne, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : ∀ i, (a i).2 = (a' i).2
  · have h' : ((pairEquiv n).symm a).2 = ((pairEquiv n).symm a').2 := funext h
    rw [ite_eq_left h, ite_eq_left h', mul_one]
    rfl
  · have h' : ¬((pairEquiv n).symm a).2 = ((pairEquiv n).symm a').2 := fun e =>
      h fun i => congrFun e i
    rw [ite_eq_right h, ite_eq_right h', mul_zero]

theorem exists_extension {σ : Matrix (BitTriple n) (BitTriple n) ℂ} (hσ : σ.PosSemidef) :
    ∃ τ : Matrix (Fin n → Word) (Fin n → Word) ℂ, τ.PosSemidef ∧ τ.trace.re = σ.trace.re ∧
      marginal cutAB τ = (marginalAB σ).submatrix (pairEquiv n).symm (pairEquiv n).symm ∧
      marginal cutAC τ = (marginalAC σ).submatrix (pairEquiv n).symm (pairEquiv n).symm ∧
      fidelity (rhoPow n) σ ^ 2 ≤ (star (statePow n) ⬝ᵥ (τ *ᵥ statePow n)).re := by
  obtain ⟨T, hT, htr⟩ := exists_trace_eq_fidelity hσ (stateMatrix n)
  rw [← rhoPow_eq] at htr
  set N := hσ.1.cfc Real.sqrt * T with hN
  have hK : (σ - N * Nᴴ).PosSemidef := hT
  set w : BitTriple n × Bits n → ℂ := fun p => N p.1 p.2 with hw
  set v : BitTriple n × Bits n → ℂ := fun p => stateMatrix n p.1 p.2 with hv
  set K : Matrix (BitTriple n × Bits n) (BitTriple n × Bits n) ℂ :=
    vecMulVec w (star w) + (σ - N * Nᴴ) ⊗ₖ vecMulVec (basisZero n) (star (basisZero n)) with hKdef
  have hKpsd : K.PosSemidef :=
    (posSemidef_vecMulVec_self_star w).add
      (hK.kronecker (posSemidef_vecMulVec_self_star (basisZero n)))
  have hsumb : ∀ c : ℂ, ∑ d : Bits n, c * (basisZero n d * star (basisZero n d)) = c := by
    intro c
    simp [basisZero]
  have hmarg : ∀ x y : BitTriple n, ∑ d : Bits n, K (x, d) (y, d) = σ x y := by
    intro x y
    simp only [hKdef, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply,
      Pi.star_apply, hw]
    rw [Finset.sum_add_distrib, hsumb]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    ring
  refine ⟨K.submatrix (wordEquiv n).symm (wordEquiv n).symm,
    (posSemidef_submatrix_equiv _).mpr hKpsd, ?_, ?_, ?_, ?_⟩
  · have hKtr : K.trace = σ.trace := by
      simp only [trace, diag]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ => hmarg x x
    rw [trace_submatrix_equiv, hKtr]
  · rw [(marginal_cut_submatrix _).1]
    congr 1
    ext x y
    simp only [Matrix.of_apply, marginalAB]
    exact Finset.sum_congr rfl fun c _ => hmarg _ _
  · rw [(marginal_cut_submatrix _).2]
    congr 1
    ext x y
    simp only [Matrix.of_apply, marginalAC]
    exact Finset.sum_congr rfl fun b _ => hmarg _ _
  · have hΩ : statePow n = v ∘ (wordEquiv n).symm := rfl
    rw [hΩ, dotProduct_submatrix_mulVec]
    set z := star v ⬝ᵥ w with hz
    have hz' : star w ⬝ᵥ v = star z := by
      simp only [hz, dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hzF : z = (fidelity (rhoPow n) σ : ℂ) := by
      rw [← htr, hz, trace, Matrix.mul_assoc, ← hN]
      simp only [dotProduct, diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hv, hw,
        Pi.star_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hsplit : star v ⬝ᵥ (K *ᵥ v) = z * star z + star v ⬝ᵥ
        (((σ - N * Nᴴ) ⊗ₖ vecMulVec (basisZero n) (star (basisZero n))) *ᵥ v) := by
      rw [hKdef, add_mulVec, dotProduct_add, ← hz', hz]
      congr 1
      simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    have hKb := hK.kronecker (posSemidef_vecMulVec_self_star (basisZero n))
    have hq := hKb.dotProduct_mulVec_nonneg v
    have hq' : 0 ≤ (star v ⬝ᵥ (((σ - N * Nᴴ) ⊗ₖ vecMulVec (basisZero n)
        (star (basisZero n))) *ᵥ v)).re := by
      simpa using (Complex.le_def.mp hq).1
    rw [hsplit, Complex.add_re, hzF, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, sq]
    linarith

theorem fidelity_sq_le_of_minEntropy_bounds {σ : Matrix (BitTriple n) (BitTriple n) ℂ}
    (hσ : σ.PosSemidef) {c : ℝ} (hc : 0 < c) (htr : c * σ.trace.re ≤ 1)
    {μ μ' : Matrix (Bits n) (Bits n) ℂ} (hμ : μ.PosSemidef) (hμtr : μ.trace.re ≤ 1)
    (hμ' : μ'.PosSemidef) (hμ'tr : μ'.trace.re ≤ 1)
    (hAB : (Real.exp (-(n * conditionalRate)) • (μ ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) -
      c • marginalAB σ).PosSemidef)
    (hAC : (Real.exp (-(n * conditionalRate)) • (μ' ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) -
      c • marginalAC σ).PosSemidef) :
    c * fidelity (rhoPow n) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) := by
  obtain ⟨τ, hτ, hτtr, hτAB, hτAC, hτF⟩ := exists_extension hσ
  have hpsd : (c • τ).PosSemidef := hτ.smul hc.le
  have htr' : (c • τ).trace.re ≤ 1 := by
    rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul, hτtr]
    exact htr
  have h1 : (Real.exp (-(n * conditionalRate)) • tensorOne μ -
      marginal cutAB (c • τ)).PosSemidef := by
    rw [B0048.marginal_smul, hτAB, tensorOne_eq]
    have h := (posSemidef_submatrix_equiv (pairEquiv n).symm).mpr hAB
    convert h using 1
    ext x y
    simp [Matrix.submatrix_apply]
  have h2 : (Real.exp (-(n * conditionalRate)) • tensorOne μ' -
      marginal cutAC (c • τ)).PosSemidef := by
    rw [B0048.marginal_smul, hτAC, tensorOne_eq]
    have h := (posSemidef_submatrix_equiv (pairEquiv n).symm).mpr hAC
    convert h using 1
    ext x y
    simp [Matrix.submatrix_apply]
  obtain ⟨-, -, h3⟩ := B0048.no_conditional_smoothing n (c • τ) μ μ' hpsd htr' hμ hμtr hμ' hμ'tr
    h1 h2
  rw [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul] at h3
  calc c * fidelity (rhoPow n) σ ^ 2
      ≤ c * (star (statePow n) ⬝ᵥ (τ *ᵥ statePow n)).re := mul_le_mul_of_nonneg_left hτF hc.le
    _ ≤ Real.exp (-(n : ℝ) / 2000000) := h3

end B0085
