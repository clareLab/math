module

public import B0085.Extension

@[expose] public section

namespace B0085

open Matrix Statements B0031.Statements B0048.Statements
open scoped ComplexOrder Kronecker

theorem exp_quarter_sq (n : ℕ) :
    Real.exp (-(n : ℝ) / 4000000) ^ 2 = Real.exp (-(n : ℝ) / 2000000) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

theorem half_pow_eq_exp (n : ℕ) : (1 / 2 : ℝ) ^ n = Real.exp (-(n * Real.log 2)) := by
  rw [show -(n * Real.log 2) = n * (-Real.log 2) by ring, Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

theorem exp_rate_mul_half_pow (n : ℕ) :
    Real.exp (-(n * (Real.log 3 / 2 - 1 / 2000))) * (1 / 2 : ℝ) ^ n = eigenvalueBound n := by
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [half_pow_eq_exp, ← Real.exp_add, eigenvalueBound, typicalThreshold,
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  congr 1
  field_simp
  ring

theorem smoothMinEntropy_marginal_ge (normalized : Bool) {ε : ℝ} (n : ℕ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hn : 2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2) ≤ n) :
    ((n * (Real.log 3 / 2 - 1 / 2000) - (if normalized then Real.log 2 else 0) : ℝ) : EReal) ≤
      smoothMinEntropy normalized ε (marginalAB (rhoPow n)) := by
  have hδ := removedWeight_le (n := n) hε0 hn
  have hδ0 := removedWeight_nonneg (n := n)
  have hε2 : ε ^ 2 < 1 := by nlinarith
  have hρ := posSemidef_piKronecker_singleMarginal (n := n)
  have hρtr : (piKronecker (fun _ : Fin n => singleMarginal cutAB)).trace.re = 1 := by
    rw [trace_piKronecker_singleMarginal, Complex.one_re]
  have hτ := posSemidef_typicalPart (n := n)
  have hτtr : (typicalPart n).trace.re = 1 - removedWeight n := by
    rw [trace_typicalPart, Complex.ofReal_re]
  have hF : 1 - removedWeight n ≤
      fidelity (piKronecker (fun _ : Fin n => singleMarginal cutAB)) (typicalPart n) := by
    have h := norm_trace_le_fidelity hρ hτ sqrtFactor_mul_conjTranspose
      keptFactor_mul_eq_typicalPart.1
    rw [keptFactor_mul_eq_typicalPart.2, trace_typicalPart, Complex.norm_real,
      Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  set μ0 : Matrix (Bits n) (Bits n) ℂ := ((1 / 2 : ℝ) ^ n) • (1 : Matrix (Bits n) (Bits n) ℂ)
    with hμ0
  have hμ0psd : μ0.PosSemidef := PosSemidef.one.smul (by positivity)
  have hμ0tr : μ0.trace.re ≤ 1 := by
    rw [hμ0, trace_smul, trace_one, Complex.real_smul, Complex.re_ofReal_mul, Complex.natCast_re,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  have hkron : ∀ c : ℝ, c • (μ0 ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) =
      ((c * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (1 : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ) := by
    intro c
    rw [hμ0, smul_kronecker, one_kronecker_one, smul_smul, ofReal_smul_eq]
  have htransport : ∀ (a : ℂ) (Y : Matrix (Fin n → Pair) (Fin n → Pair) ℂ),
      a • (1 : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ) - Y.submatrix (pairEquiv n)
        (pairEquiv n) = (a • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) - Y).submatrix
          (pairEquiv n) (pairEquiv n) := by
    intro a Y
    ext x y
    simp [Matrix.one_apply]
  have hmarg := (marginal_rhoPow n).1
  have hθ := exp_rate_mul_half_pow n
  set lam := (n : ℝ) * (Real.log 3 / 2 - 1 / 2000) with hlam
  have hθpos : 0 < eigenvalueBound n := Real.exp_pos _
  cases normalized with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    have hH : (lam : EReal) ≤ condMinEntropy ((typicalPart n).submatrix (pairEquiv n)
        (pairEquiv n)) := by
      apply le_condMinEntropy
      refine ⟨μ0, hμ0psd, hμ0tr, ?_⟩
      rw [hkron, hθ, htransport]
      exact (posSemidef_submatrix_equiv _).mpr posSemidef_bound_sub_typicalPart
    refine hH.trans (le_sSup ⟨_, ⟨(posSemidef_submatrix_equiv _).mpr hτ, ?_, ?_⟩, rfl⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [trace_submatrix_equiv, hτtr]
      linarith
    · rw [hmarg, purifiedDistance_submatrix _ hρ hτ]
      refine purifiedDistance_le_of_fidelity hρtr hε0.le ?_
      nlinarith
  | true =>
    simp only [↓reduceIte]
    have hδ1 : 0 < 1 - removedWeight n := by linarith
    set c := 1 / (1 - removedWeight n) with hc
    have hc0 : 0 < c := by positivity
    have hc2 : c ≤ 2 := by
      rw [hc, div_le_iff₀ hδ1]
      linarith
    have hcδ : c * (1 - removedWeight n) = 1 := by
      rw [hc]
      field_simp
    have hτ' : ((c : ℂ) • typicalPart n).PosSemidef := by
      rw [ofReal_smul_eq]
      exact hτ.smul hc0.le
    have hB : ((Real.sqrt c : ℂ) • keptFactor (n := n)) *
        ((Real.sqrt c : ℂ) • keptFactor (n := n))ᴴ = (c : ℂ) • typicalPart n := by
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc0.le,
        keptFactor_mul_eq_typicalPart.1]
    have hF' : Real.sqrt c * (1 - removedWeight n) ≤
        fidelity (piKronecker (fun _ : Fin n => singleMarginal cutAB))
          ((c : ℂ) • typicalPart n) := by
      have h := norm_trace_le_fidelity hρ hτ' sqrtFactor_mul_conjTranspose hB
      rw [Matrix.mul_smul, trace_smul, keptFactor_mul_eq_typicalPart.2, trace_typicalPart,
        smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    have hH : ((lam - Real.log 2 : ℝ) : EReal) ≤ condMinEntropy
        (((c : ℂ) • typicalPart n).submatrix (pairEquiv n) (pairEquiv n)) := by
      apply le_condMinEntropy
      refine ⟨μ0, hμ0psd, hμ0tr, ?_⟩
      have e2 : Real.exp (-(lam - Real.log 2)) * (1 / 2 : ℝ) ^ n = 2 * eigenvalueBound n := by
        rw [show -(lam - Real.log 2) = -lam + Real.log 2 by ring, Real.exp_add,
          Real.exp_log (by norm_num), ← hθ]
        ring
      rw [hkron, e2, htransport]
      refine (posSemidef_submatrix_equiv _).mpr ?_
      have h1 := posSemidef_bound_sub_typicalPart (n := n)
      have h2 : (((2 - c) * eigenvalueBound n : ℝ) : ℂ) •
          (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) |>.PosSemidef := by
        rw [ofReal_smul_eq]
        exact PosSemidef.one.smul (mul_nonneg (by linarith) hθpos.le)
      have h3 := (h1.smul hc0.le).add h2
      convert h3 using 1
      rw [smul_sub, ← ofReal_smul_eq c ((eigenvalueBound n : ℂ) • 1), ← ofReal_smul_eq c,
        smul_smul, ← Complex.ofReal_mul]
      rw [show ((2 * eigenvalueBound n : ℝ) : ℂ) = ((c * eigenvalueBound n : ℝ) : ℂ) +
        (((2 - c) * eigenvalueBound n : ℝ) : ℂ) by push_cast; ring, add_smul]
      abel
    refine hH.trans (le_sSup ⟨_, ⟨(posSemidef_submatrix_equiv _).mpr hτ', ?_, ?_⟩, rfl⟩)
    · simp only [↓reduceIte]
      rw [trace_submatrix_equiv, trace_smul, smul_eq_mul, trace_typicalPart, ← Complex.ofReal_mul,
        Complex.ofReal_re, hcδ]
    · rw [hmarg, purifiedDistance_submatrix _ hρ hτ']
      refine purifiedDistance_le_of_fidelity hρtr hε0.le ?_
      have hs := Real.sq_sqrt hc0.le
      have hs0 := Real.sqrt_nonneg c
      have h4 : (Real.sqrt c * (1 - removedWeight n)) ^ 2 = 1 - removedWeight n := by
        rw [mul_pow, hs]
        nlinarith
      have h5 := pow_le_pow_left₀ (mul_nonneg hs0 hδ1.le) hF' 2
      linarith

theorem fidelity_bound_of_smoothed : FidelityBoundOfSmoothedEntropies := by
  intro normalized ε L n hε0 hε1 hn hL σ hσ htr hAB hAC
  have hH := smoothMinEntropy_marginal_ge normalized n hε0 hε1 hn
  have hrate : (n : ℝ) * conditionalRate ≤ n * (Real.log 3 / 2 - 1 / 2000) -
      (if normalized then Real.log 2 else 0) - L := by
    unfold conditionalRate
    linarith
  have hsub : ((n * (Real.log 3 / 2 - 1 / 2000) - (if normalized then Real.log 2 else 0) - L : ℝ) :
      EReal) ≤ smoothMinEntropy normalized ε (marginalAB (rhoPow n)) - (L : EReal) := by
    rw [EReal.coe_sub]
    exact EReal.sub_le_sub hH le_rfl
  have hRB : ((n * conditionalRate : ℝ) : EReal) ≤ condMinEntropy (marginalAB σ) :=
    (EReal.coe_le_coe_iff.mpr hrate).trans (hsub.trans hAB)
  have hRC : ((n * conditionalRate : ℝ) : EReal) ≤ condMinEntropy (marginalAC σ) := by
    rw [marginalAC_rhoPow_eq] at hAC
    exact (EReal.coe_le_coe_iff.mpr hrate).trans (hsub.trans hAC)
  have key : ∀ η : ℝ, 0 < η →
      Real.exp (-η) * fidelity (rhoPow n) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) := by
    intro η hη
    obtain ⟨μ, hμ, hμtr, hμpos⟩ := mem_minEntropyFeasible_of_le_condMinEntropy hRB hη
    obtain ⟨μ', hμ', hμ'tr, hμ'pos⟩ := mem_minEntropyFeasible_of_le_condMinEntropy hRC hη
    have he := Real.exp_pos (-η)
    have e : ∀ M : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ, ∀ ν : Matrix (Bits n) (Bits n) ℂ,
        Real.exp (-η) • (Real.exp (-(n * conditionalRate - η)) •
          (ν ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) - M) =
        Real.exp (-(n * conditionalRate)) • (ν ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) -
          Real.exp (-η) • M := by
      intro M ν
      rw [smul_sub, smul_smul, ← Real.exp_add,
        show -η + -(n * conditionalRate - η) = -(n * conditionalRate) by ring]
    refine fidelity_sq_le_of_minEntropy_bounds hσ he ?_ hμ hμtr hμ' hμ'tr ?_ ?_
    · have h1 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [re_trace_nonneg hσ]
    · rw [← e]
      exact hμpos.smul he.le
    · rw [← e]
      exact hμ'pos.smul he.le
  have hF0 := fidelity_nonneg (posSemidef_rhoPow n) hσ
  have hF2 : fidelity (rhoPow n) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) := by
    by_contra hcon
    push Not at hcon
    have hE := Real.exp_pos (-(n : ℝ) / 2000000)
    have hFpos : 0 < fidelity (rhoPow n) σ ^ 2 := hE.trans hcon
    set η := (fidelity (rhoPow n) σ ^ 2 - Real.exp (-(n : ℝ) / 2000000)) /
      (2 * fidelity (rhoPow n) σ ^ 2) with hη
    have hη0 : 0 < η := div_pos (sub_pos.mpr hcon) (by positivity)
    have h1 := key η hη0
    have h2 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    have h3 := le_trans (mul_le_mul_of_nonneg_right h2 hFpos.le) h1
    have hηF : η * fidelity (rhoPow n) σ ^ 2 =
        (fidelity (rhoPow n) σ ^ 2 - Real.exp (-(n : ℝ) / 2000000)) / 2 := by
      rw [hη, div_mul_eq_mul_div, mul_div_mul_right _ _ hFpos.ne']
    have e : (1 - η) * fidelity (rhoPow n) σ ^ 2 =
        fidelity (rhoPow n) σ ^ 2 - η * fidelity (rhoPow n) σ ^ 2 := by ring
    linarith
  rw [← exp_quarter_sq] at hF2
  exact (pow_le_pow_iff_left₀ hF0 (Real.exp_pos _).le two_ne_zero).mp hF2

end B0085
