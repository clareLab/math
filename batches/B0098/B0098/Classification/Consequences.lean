module

public import B0098.Classification.Entropy
public import B0098.Classification.Necessity

@[expose] public section

namespace B0098

open Matrix Statements Filter Topology B0031 B0031.Statements
open scoped ComplexOrder MatrixOrder

section Entropy

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem le_minEntropy_of_lamMax_le {M : Matrix ι ι ℂ} {x : ℝ}
    (h : lamMax M ≤ Real.exp (-x)) : (x : EReal) ≤ minEntropy M := by
  unfold minEntropy
  split_ifs with h0
  · exact le_top
  · have hlog : Real.log (lamMax M) ≤ -x := (Real.log_le_iff_le_exp (not_le.mp h0)).mpr h
    exact EReal.coe_le_coe_iff.mpr (by linarith)

theorem lamMax_le_of_le_minEntropy {M : Matrix ι ι ℂ} {x : ℝ} (h : (x : EReal) ≤ minEntropy M) :
    lamMax M ≤ Real.exp (-x) := by
  unfold minEntropy at h
  split_ifs at h with h0
  · exact h0.trans (Real.exp_pos _).le
  · have hx : x ≤ -Real.log (lamMax M) := EReal.coe_le_coe_iff.mp h
    have hpos : 0 < lamMax M := not_le.mp h0
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith)

end Entropy

theorem rhoPow_eq (n : ℕ) : rhoPow n = vecMulVec (statePow n) (star (statePow n)) := rfl

theorem witness_distances {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (hσ : Subnormalised σ)
    (hO : (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ≤ Real.exp (-(n : ℝ) / 2000000)) :
    fidelity (rhoPow n) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) ∧
      Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (rhoPow n) σ ∧
      1 - Real.exp (-(n : ℝ) / 2000000) ≤ traceDistance (rhoPow n) σ := by
  obtain ⟨hF, hPd, hΔ⟩ := (rank_one_fidelity _ (statePow n) (statePow_unit n)).1 σ hσ
  rw [rhoPow_eq]
  refine ⟨by rw [hF]; exact hO, ?_, by linarith⟩
  calc Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤
        Real.sqrt (1 - (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re) :=
        Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt (purifiedDistance (vecMulVec (statePow n) (star (statePow n))) σ ^ 2) := by
        rw [hPd]
    _ = purifiedDistance (vecMulVec (statePow n) (star (statePow n))) σ :=
        Real.sqrt_sq (Real.sqrt_nonneg _)

theorem posSemidef_smul_one_sub_pairMarginal {n : ℕ} (e : Pair → Pair → Word)
    (he : e = cutAB ∨ e = cutAC) {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (hσ : σ.PosSemidef) {x : ℝ} (h : (x : EReal) ≤ minEntropy (pairMarginal e σ)) :
    (Real.exp (-x) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
      pairMarginal e σ).PosSemidef :=
  (lamMax_le_iff (posSemidef_pairMarginal e he hσ).1.1 _).mp (lamMax_le_of_le_minEntropy h)

theorem witness_four_parties : WitnessFourParties := by
  intro ε hε n hn σ hσ hAB hAC
  obtain ⟨τ, hτ, htr, hP, -, hlam⟩ := exists_flat_approximant hε hn
  have hre : τ.trace.re = 1 := by rw [htr, Complex.one_re]
  have hmin := le_minEntropy_of_lamMax_le (x := n * rate) hlam
  have hbound : ∀ e : Pair → Pair → Word, (e = cutAB ∨ e = cutAC) →
      smoothMinEntropyNormalised ε (pairMarginal e (rhoPow n)) ≤
        minEntropy (pairMarginal e σ) →
      (Real.exp (-(n * rate)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
        pairMarginal e σ).PosSemidef := by
    intro e he h
    have hτball : purifiedDistance (pairMarginal e (rhoPow n)) τ ≤ ε := by
      rcases he with rfl | rfl
      · exact hP
      · rw [pairMarginal_cutAC_eq_cutAB]
        exact hP
    exact posSemidef_smul_one_sub_pairMarginal e he hσ.1
      (hmin.trans ((le_iSup₂_of_le τ ⟨hτ, hre, hτball⟩ le_rfl).trans h))
  have hO := no_simultaneous_smoothing n σ hσ.1 hσ.2
    (Or.inr ⟨hbound cutAB (Or.inl rfl) hAB, hbound cutAC (Or.inr rfl) hAC⟩)
  exact witness_distances hσ hO.2.2

theorem purity_bits_le {n : ℕ} {μ δ : ℝ} (hμ : μ < 1) (hδl : δ * Real.log 2 ≤ 1 / 2000)
    (hn : 4000 * Real.log (1 / (1 - μ)) ≤ n) :
    (1 - μ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(n * ((Real.log 2 + Real.log 3 / 2) / Real.log 2 - δ))) ≤
      Real.exp (-(n * rate)) := by
  have hs : 0 < 1 - μ := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 - μ) ^ (-2 : ℤ) = Real.exp (-2 * Real.log (1 - μ)) := by
    rw [← Real.exp_log (zpow_pos hs (-2)), Real.log_zpow]
    norm_num
  have h2 : (2 : ℝ) ^ (-(n * ((Real.log 2 + Real.log 3 / 2) / Real.log 2 - δ))) =
      Real.exp (-(n * (Real.log 2 + Real.log 3 / 2)) + n * (δ * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    have hdiv : Real.log 2 * ((Real.log 2 + Real.log 3 / 2) / Real.log 2) =
        Real.log 2 + Real.log 3 / 2 := mul_div_cancel₀ _ hl2.ne'
    linear_combination (-(n : ℝ)) * hdiv
  have hlog : Real.log (1 / (1 - μ)) = -Real.log (1 - μ) := by rw [one_div, Real.log_inv]
  rw [hlog] at hn
  rw [h1, h2, ← Real.exp_add, rate]
  refine Real.exp_le_exp.mpr ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left hδl hn0]

theorem pairMarginal_smul {n : ℕ} (e : Pair → Pair → Word) (t : ℝ)
    (Ψ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    pairMarginal e (t • Ψ) = t • pairMarginal e Ψ := by
  ext a a'
  simp only [pairMarginal, B0031.Statements.marginal, Matrix.smul_apply, Finset.smul_sum]

theorem overlap_le_of_purity {n : ℕ} {μ δ : ℝ} (hμ : μ < 1) (hδl : δ * Real.log 2 ≤ 1 / 2000)
    (hn : 4000 * Real.log (1 / (1 - μ)) ≤ n) {Ψ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (hΨ : Ψ.PosSemidef) (hAB : PurityBits (pairMarginal cutAB Ψ) μ δ)
    (hAC : PurityBits (pairMarginal cutAC Ψ) μ δ) :
    (star (statePow n) ⬝ᵥ (Ψ *ᵥ statePow n)).re ≤
      max 1 Ψ.trace.re * Real.exp (-(n : ℝ) / 2000000) := by
  have hb := purity_bits_le (n := n) hμ hδl hn
  have ht1 : 1 ≤ max 1 Ψ.trace.re := le_max_left _ _
  have ht0 : 0 < max 1 Ψ.trace.re := by linarith
  have hΨ' : ((max 1 Ψ.trace.re)⁻¹ • Ψ).PosSemidef := hΨ.smul (inv_nonneg.mpr ht0.le)
  have htr' : ((max 1 Ψ.trace.re)⁻¹ • Ψ).trace.re ≤ 1 := by
    rw [trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_le_iff₀ ht0, mul_one]
    exact le_max_right _ _
  have hpur : ∀ e : Pair → Pair → Word, (e = cutAB ∨ e = cutAC) →
      PurityBits (pairMarginal e Ψ) μ δ →
      (pairMarginal e ((max 1 Ψ.trace.re)⁻¹ • Ψ) *
        pairMarginal e ((max 1 Ψ.trace.re)⁻¹ • Ψ)).trace.re ≤ Real.exp (-(n * rate)) := by
    intro e he h
    have hM := (posSemidef_pairMarginal e he hΨ).1
    have h0 := re_trace_mul_nonneg hM hM
    rw [pairMarginal_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
      Complex.smul_re, smul_eq_mul]
    have hinv : (max 1 Ψ.trace.re)⁻¹ * (max 1 Ψ.trace.re)⁻¹ ≤ 1 := by
      have : (max 1 Ψ.trace.re)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
      nlinarith [inv_nonneg.mpr ht0.le]
    unfold PurityBits at h
    nlinarith [mul_le_mul_of_nonneg_right hinv h0]
  have hO := no_simultaneous_smoothing n _ hΨ' htr'
    (Or.inl ⟨hpur cutAB (Or.inl rfl) hAB, hpur cutAC (Or.inr rfl) hAC⟩)
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul,
    inv_mul_le_iff₀ ht0] at hO
  exact hO.2.2

theorem purity_trace_norm_bound : PurityTraceNormBound := by
  intro μ δ hμ hδ hδl n hn Ψ hΨ hAB hAC
  have hO := overlap_le_of_purity hμ hδl hn hΨ hAB hAC
  have h := ((rank_one_fidelity _ (statePow n) (statePow_unit n)).2 Ψ hΨ).1
  rw [rhoPow_eq]
  linarith

theorem purity_trace_norm_bound_normalised : PurityTraceNormBoundNormalised := by
  intro μ δ hμ hδ hδl n hn Ψ hΨ htr hAB hAC
  have hO := overlap_le_of_purity hμ hδl hn hΨ hAB hAC
  have hre : Ψ.trace.re = 1 := by rw [htr, Complex.one_re]
  rw [hre, max_self, one_mul] at hO
  have hsub : Subnormalised Ψ := ⟨hΨ, hre.le⟩
  have h := ((rank_one_fidelity _ (statePow n) (statePow_unit n)).1 Ψ hsub).2.2
  have hΔ : traceDistance (vecMulVec (statePow n) (star (statePow n))) Ψ =
      traceNorm (Ψ - vecMulVec (statePow n) (star (statePow n))) / 2 := by
    rw [traceDistance, traceNorm_sub_comm (vecMulVec (statePow n) (star (statePow n))) Ψ,
      ← rhoPow_eq, trace_rhoPow n, hre, Complex.one_re,
      sub_self, abs_zero, zero_div, add_zero]
  rw [rhoPow_eq]
  linarith

theorem typicality_fails : TypicalityFails := by
  rintro ⟨ν, μ, hν, hμ, h⟩
  obtain ⟨ε, ⟨hνε, hμε⟩, hε⟩ : ∃ ε, (ν ε < 1 / 2 ∧ μ ε < 1) ∧ ε ∈ Set.Ioi (0 : ℝ) :=
    (((hν.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hμ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).and self_mem_nhdsWithin).exists
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≠ 0 := hl2.ne'
  obtain ⟨N, hN⟩ := h ε hε (1 / (2000 * Real.log 2)) (one_div_pos.mpr (mul_pos (by norm_num) hl2))
  obtain ⟨N₂, hN₂⟩ := exists_nat_exp_le (α := 1 / 2000000) (δ := 1 / 3) (by norm_num)
    (by norm_num)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4000 * Real.log (1 / (1 - μ ε)))
  obtain ⟨Ψ, hΨ, hnorm, hAB, hAC⟩ := hN (max N (max N₂ N₃)) (le_max_left _ _)
  have hδ : 1 / (2000 * Real.log 2) * Real.log 2 ≤ 1 / 2000 := le_of_eq (by field_simp)
  have hn3 : 4000 * Real.log (1 / (1 - μ ε)) ≤ (max N (max N₂ N₃) : ℕ) := by
    have : (N₃ : ℝ) ≤ (max N (max N₂ N₃) : ℕ) := by
      exact_mod_cast le_trans (le_max_right N₂ N₃) (le_max_right _ _)
    linarith
  have hb := purity_trace_norm_bound (μ ε) (1 / (2000 * Real.log 2)) hμε
    (one_div_pos.mpr (mul_pos (by norm_num) hl2)).le hδ _ hn3 Ψ hΨ hAB hAC
  have htr := ((rank_one_fidelity _ (statePow (max N (max N₂ N₃)))
    (statePow_unit _)).2 Ψ hΨ).2
  rw [← rhoPow_eq] at htr
  have he : Real.exp (-((max N (max N₂ N₃) : ℕ) : ℝ) / 2000000) ≤ 1 / 3 := by
    rw [show -((max N (max N₂ N₃) : ℕ) : ℝ) / 2000000 =
      -(1 / 2000000 * ((max N (max N₂ N₃) : ℕ) : ℝ)) by ring]
    exact hN₂ _ (le_trans (le_max_left N₂ N₃) (le_max_right _ _))
  have hm : max 1 Ψ.trace.re ≤ 3 / 2 :=
    max_le (by norm_num) (by linarith [(abs_le.mp htr).2])
  have := mul_le_mul hm he (Real.exp_pos _).le (by norm_num)
  linarith

theorem smoothing_with_slack_fails : SmoothingWithSlackFails := by
  intro ε δ hε hδ hδ1
  have hl3 := one_lt_log_three
  have hL : 0 < Real.log 3 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_exp_le
    (α := 2 * ((1 / 1000 - δ) / 2) ^ 2 / Real.log 3 ^ 2) (δ := ε ^ 2 / 2)
    (div_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) (pow_pos hL 2))
    (half_pos (pow_pos hε 2))
  refine ⟨N, fun n hn σ hσ hAB hAC => ?_⟩
  have hW := conjTranspose_witnessBasis_mul n
  have hμ : ∀ J : Fin n → Fin 4, 0 ≤ ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) :=
    fun J => Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
  have hw := typical_weight n ((1 / 1000 - δ) / 2) (by linarith)
  obtain ⟨Γ, hΓ, hΓc, hΔ⟩ := exists_truncation (witnessBasis n) hW _ hμ
    (sum_prod_weight n).le (Real.exp_pos (-(n * (Real.log 2 + Real.log 3 / 2 -
      (1 / 1000 - δ) / 2)))).le
  rw [← pairMarginal_rhoPow_eq] at hΔ
  have hη : 2 * ∑ J : Fin n → Fin 4,
      (if Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - (1 / 1000 - δ) / 2))) <
          ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6)
        then ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) else 0) ≤ ε ^ 2 := by
    have h := hN n hn
    rw [show -(2 * ((1 / 1000 - δ) / 2) ^ 2 / Real.log 3 ^ 2 * (n : ℝ)) =
      -(2 * n * ((1 / 1000 - δ) / 2) ^ 2 / Real.log 3 ^ 2) by ring] at h
    linarith
  have hωsub : Subnormalised (pairMarginal cutAB (rhoPow n)) := by
    have h : (pairMarginal cutAB (rhoPow n)).PosSemidef ∧
        (pairMarginal cutAB (rhoPow n)).trace = (rhoPow n).trace :=
      posSemidef_pairMarginal cutAB (Or.inl rfl) (posSemidef_vecMulVec_self_star (statePow n))
    refine ⟨h.1, ?_⟩
    rw [h.2]
    show (rhoPow n).trace.re ≤ 1
    rw [trace_rhoPow, Complex.one_re]
  have hP : purifiedDistance (pairMarginal cutAB (rhoPow n)) Γ ≤ ε :=
    (purifiedDistance_le_sqrt hωsub hΓ).trans
      ((Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hε.le))
  have hlamΓ := (lamMax_le_iff hΓ.1.1 _).mpr hΓc
  have hHΓ := le_minEntropy_of_lamMax_le hlamΓ
  have hbound : ∀ e : Pair → Pair → Word, (e = cutAB ∨ e = cutAC) →
      smoothMinEntropy ε (pairMarginal e (rhoPow n)) - ((n * δ : ℝ) : EReal) ≤
        minEntropy (pairMarginal e σ) →
      (Real.exp (-(n * rate)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
        pairMarginal e σ).PosSemidef := by
    intro e he h
    have hball : purifiedDistance (pairMarginal e (rhoPow n)) Γ ≤ ε := by
      rcases he with rfl | rfl
      · exact hP
      · rw [pairMarginal_cutAC_eq_cutAB]
        exact hP
    have h1 : (((n * (Real.log 2 + Real.log 3 / 2 - (1 / 1000 - δ) / 2) : ℝ) : EReal) -
        ((n * δ : ℝ) : EReal)) ≤ minEntropy (pairMarginal e σ) :=
      (EReal.sub_le_sub (hHΓ.trans (le_iSup₂_of_le Γ ⟨hΓ, hball⟩ le_rfl)) le_rfl).trans h
    rw [← EReal.coe_sub] at h1
    have h2 := lamMax_le_of_le_minEntropy h1
    have hσe := (posSemidef_pairMarginal e he hσ.1).1
    refine (lamMax_le_iff hσe.1 _).mp (h2.trans (Real.exp_le_exp.mpr ?_))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [rate]
    nlinarith
  have hO := no_simultaneous_smoothing n σ hσ.1 hσ.2
    (Or.inr ⟨hbound cutAB (Or.inl rfl) hAB, hbound cutAC (Or.inr rfl) hAC⟩)
  exact (witness_distances hσ hO.2.2).2.1

end B0098
