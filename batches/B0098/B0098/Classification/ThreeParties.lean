module

public import B0098.Classification.Consequences

@[expose] public section

namespace B0098

open Matrix Statements Filter Topology B0031 B0031.Statements
open scoped ComplexOrder MatrixOrder

variable {n : ℕ}

def wordEquiv (n : ℕ) : (Fin n → Config3) × (Fin n → Fin 2) ≃ (Fin n → Word) where
  toFun p := fun i => ((p.1 i).1, (p.1 i).2.1, (p.1 i).2.2, p.2 i)
  invFun w := (fun i => ((w i).1, (w i).2.1, (w i).2.2.1), fun i => (w i).2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def threePartyFactor (n : ℕ) : Matrix (Fin n → Config3) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x d => statePow n (wordEquiv n (x, d))

theorem traceD_rhoPow (n : ℕ) :
    traceD (rhoPow n) = threePartyFactor n * (threePartyFactor n)ᴴ := by
  ext x y
  simp only [traceD, rhoPow, vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply,
    threePartyFactor, of_apply]
  rfl

theorem trace_traceD (M : Matrix (Fin n → Word) (Fin n → Word) ℂ) : (traceD M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, traceD]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (wordEquiv n) _ _ fun p => rfl

theorem marginal3_traceD (e₃ : Pair → Fin 2 → Config3) (e : Pair → Pair → Word)
    (hrel : ∀ (a : Pair) (q : Pair), e a q = ((e₃ a q.1).1, (e₃ a q.1).2.1, (e₃ a q.1).2.2, q.2))
    (M : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    marginal3 e₃ (traceD M) = pairMarginal e M := by
  ext a a'
  simp only [marginal3, traceD, pairMarginal, B0031.Statements.marginal]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => Fin 2)).symm) _ _
    fun p => ?_
  congr 1 <;> funext i <;> rw [hrel] <;> rfl

theorem marginal3_traceD_cutAB (M : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    marginal3 cut3AB (traceD M) = pairMarginal cutAB M :=
  marginal3_traceD cut3AB cutAB (fun _ _ => rfl) M

theorem marginal3_traceD_cutAC (M : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    marginal3 cut3AC (traceD M) = pairMarginal cutAC M :=
  marginal3_traceD cut3AC cutAC (fun _ _ => rfl) M

theorem marginal3_eq_pairMarginal (e₃ : Pair → Fin 2 → Config3) (e : Pair → Pair → Word)
    (hrel : ∀ (a : Pair) (q : Pair), e a q = ((e₃ a q.1).1, (e₃ a q.1).2.1, (e₃ a q.1).2.2, q.2))
    {σ : Matrix (Fin n → Config3) (Fin n → Config3) ℂ}
    {σ' : Matrix ((Fin n → Config3) × (Fin n → Fin 2)) ((Fin n → Config3) × (Fin n → Fin 2)) ℂ}
    (hσ' : (fun x y => ∑ d, σ' (x, d) (y, d)) = σ) :
    pairMarginal e (σ'.submatrix (wordEquiv n).symm (wordEquiv n).symm) = marginal3 e₃ σ := by
  ext a a'
  rw [← hσ']
  simp only [marginal3, pairMarginal, B0031.Statements.marginal, submatrix_apply]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv
    ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => Fin 2)).symm) _ _
    fun p => ?_).symm
  congr 1 <;> refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [wordEquiv, hrel]

theorem witness_three_parties : WitnessThreeParties := by
  intro ε hε n hn σ hσ hAB hAC
  obtain ⟨τ, hτ, htr, hP, -, hlam⟩ := exists_flat_approximant hε hn
  have hre : τ.trace.re = 1 := by rw [htr, Complex.one_re]
  have hmin := le_minEntropy_of_lamMax_le (x := n * rate) hlam
  obtain ⟨σ', hσ'1, hσ'2, hσ'3⟩ := exists_lift (threePartyFactor n) hσ.1 (0 : Fin n → Fin 2)
  have hσ'' := hσ'1.submatrix (wordEquiv n).symm
  have htr'' : (σ'.submatrix (wordEquiv n).symm (wordEquiv n).symm).trace.re ≤ 1 := by
    rw [trace_submatrix_equiv]
    have h : σ'.trace = σ.trace := by
      rw [Matrix.trace, Fintype.sum_prod_type, Matrix.trace]
      exact Finset.sum_congr rfl fun x _ => congrFun (congrFun hσ'2 x) x
    rw [h]
    exact hσ.2
  have hbound : ∀ (e₃ : Pair → Fin 2 → Config3) (e : Pair → Pair → Word), (e = cutAB ∨ e = cutAC) →
      (∀ (a : Pair) (q : Pair), e a q = ((e₃ a q.1).1, (e₃ a q.1).2.1, (e₃ a q.1).2.2, q.2)) →
      smoothMinEntropyNormalised ε (marginal3 e₃ (traceD (rhoPow n))) ≤
        minEntropy (marginal3 e₃ σ) →
      (Real.exp (-(n * rate)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
        pairMarginal e (σ'.submatrix (wordEquiv n).symm (wordEquiv n).symm)).PosSemidef := by
    intro e₃ e he hrel h
    rw [marginal3_traceD e₃ e hrel,
      ← marginal3_eq_pairMarginal e₃ e hrel hσ'2] at h
    have hτball : purifiedDistance (pairMarginal e (rhoPow n)) τ ≤ ε := by
      rcases he with rfl | rfl
      · exact hP
      · rw [pairMarginal_cutAC_eq_cutAB]
        exact hP
    exact posSemidef_smul_one_sub_pairMarginal e he hσ''
      (hmin.trans ((le_iSup₂_of_le τ ⟨hτ, hre, hτball⟩ le_rfl).trans h))
  have hO := no_simultaneous_smoothing n _ hσ'' htr''
    (Or.inr ⟨hbound cut3AB cutAB (Or.inl rfl) (fun _ _ => rfl) hAB,
      hbound cut3AC cutAC (Or.inr rfl) (fun _ _ => rfl) hAC⟩)
  have hov : star (statePow n) ⬝ᵥ
      ((σ'.submatrix (wordEquiv n).symm (wordEquiv n).symm) *ᵥ statePow n) =
      star (fun p : (Fin n → Config3) × (Fin n → Fin 2) => threePartyFactor n p.1 p.2) ⬝ᵥ
        (σ' *ᵥ fun p => threePartyFactor n p.1 p.2) := by
    rw [← star_comp_dotProduct_submatrix_mulVec (wordEquiv n) (statePow n)]
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    rfl
  rw [hov] at hO
  have hτ3 := posSemidef_self_mul_conjTranspose (threePartyFactor n)
  have htrD : (threePartyFactor n * (threePartyFactor n)ᴴ).trace.re = 1 := by
    rw [← traceD_rhoPow, trace_traceD, trace_rhoPow, Complex.one_re]
  have hF2 := hσ'3.trans hO.2.2
  have hfid : fidelity (traceD (rhoPow n)) σ =
      traceNorm (hτ3.1.cfc Real.sqrt * hσ.1.1.cfc Real.sqrt) := by
    rw [traceD_rhoPow, fidelity_eq hτ3 hσ.1, htrD, sub_self, zero_mul, Real.sqrt_zero, add_zero]
  have hE : Real.exp (-(n : ℝ) / 2000000) = Real.exp (-(n : ℝ) / 4000000) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hFle : fidelity (traceD (rhoPow n)) σ ≤ Real.exp (-(n : ℝ) / 4000000) := by
    rw [hfid]
    have hF2' : traceNorm (hτ3.1.cfc Real.sqrt * hσ.1.1.cfc Real.sqrt) ^ 2 ≤
        Real.exp (-(n : ℝ) / 4000000) ^ 2 := by
      rw [← hE]
      exact hF2
    exact (pow_le_pow_iff_left₀ (traceNorm_nonneg _) (Real.exp_pos _).le (by norm_num)).mp hF2'
  have hτsub : Subnormalised (traceD (rhoPow n)) := by
    rw [traceD_rhoPow]
    exact ⟨hτ3, htrD.le⟩
  have hΔ := (distance_comparison _ _ σ hτsub hσ).2.2
  refine ⟨hFle, ?_, by linarith⟩
  unfold purifiedDistance
  apply Real.sqrt_le_sqrt
  have hsq : fidelity (traceD (rhoPow n)) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) := by
    rw [hfid]
    exact hF2
  linarith

end B0098
