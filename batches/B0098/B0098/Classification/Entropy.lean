module

public import B0098.Matrix.Isometry
public import B0098.Matrix.RankOne
public import B0098.Classification.Decomposition
public import B0031.Main
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0098

open Matrix Statements B0031 B0031.Statements
open scoped ComplexOrder MatrixOrder

theorem marginal_entropy : MarginalEntropy := by
  intro h
  have hW := conjTranspose_witnessBasis_mul 1
  have hM := pairMarginal_rhoPow_eq 1
  have hM' := hM ▸ h
  unfold vonNeumannEntropy
  rw [sum_eigenvalues_eq_re_trace h, cfc_congr_matrix hM h hM',
    cfc_isometry hW _ hM' Real.negMulLog_zero, trace_mul_diagonal_mul_conjTranspose hW]
  let e : Fin 4 ≃ (Fin 1 → Fin 4) :=
    ⟨fun j _ => j, fun J => J 0, fun _ => rfl, fun J => funext fun i => by
      rw [Fin.fin_one_eq_zero i]⟩
  rw [← e.sum_comp, Fin.sum_univ_four]
  have h2 : Real.negMulLog 2⁻¹ = Real.log 2 / 2 := by
    rw [Real.negMulLog, Real.log_inv]
    ring
  have h6 : Real.negMulLog 6⁻¹ = (Real.log 2 + Real.log 3) / 6 := by
    rw [Real.negMulLog, Real.log_inv, log_six_eq]
    ring
  simp [e, h2, h6]
  ring

theorem posSemidef_pairMarginal (e : Pair → Pair → Word) (he : e = cutAB ∨ e = cutAC) {n : ℕ}
    {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ} (hσ : σ.PosSemidef) :
    (pairMarginal e σ).PosSemidef ∧ (pairMarginal e σ).trace = σ.trace := by
  rcases he with rfl | rfl
  · simp only [pairMarginal, B0031.marginal_cutAB]
    exact ⟨margOf_posSemidef (cutEquiv eAB n) hσ, trace_margOf (cutEquiv eAB n) σ⟩
  · simp only [pairMarginal, B0031.marginal_cutAC]
    exact ⟨margOf_posSemidef (cutEquiv eAC n) hσ, trace_margOf (cutEquiv eAC n) σ⟩

theorem pairMarginal_cutAC_eq_cutAB (n : ℕ) :
    pairMarginal cutAC (rhoPow n) = pairMarginal cutAB (rhoPow n) := by
  rw [pairMarginal_cutAC_rhoPow, pairMarginal_cutAB_rhoPow]

theorem trace_rhoPow (n : ℕ) : (rhoPow n).trace = 1 := by
  have hP : (rhoPow n).PosSemidef := posSemidef_vecMulVec_self_star _
  have h := (posSemidef_pairMarginal cutAB (Or.inl rfl) hP).2
  have hW := conjTranspose_witnessBasis_mul n
  have hre : (rhoPow n).trace.re = 1 := by
    rw [← h, pairMarginal_rhoPow_eq, trace_mul_diagonal_mul_conjTranspose hW, sum_prod_weight]
  rw [trace_eq_ofReal hP, hre, Complex.ofReal_one]

theorem statePow_unit (n : ℕ) : star (statePow n) ⬝ᵥ statePow n = 1 := by
  rw [← trace_vecMulVec_star]
  exact trace_rhoPow n

theorem one_lt_log_three : 1 < Real.log 3 := by
  linarith [Real.log_three_gt_d9]

theorem le_threshold {ε : ℝ} {n : ℕ} (hn : threshold ε ≤ n) :
    2000000 * Real.log 3 ^ 2 * max (2 * Real.log (1 / ε)) (Real.log 2) ≤ n :=
  (Nat.le_ceil _).trans (by exact_mod_cast hn)

theorem exists_flat_approximant {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : threshold ε ≤ n) :
    ∃ τ : Matrix (Fin n → Pair) (Fin n → Pair) ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
      purifiedDistance (pairMarginal cutAB (rhoPow n)) τ ≤ ε ∧
      traceDistance (pairMarginal cutAB (rhoPow n)) τ ≤ ε ∧
      lamMax τ ≤ Real.exp (-(n * rate)) := by
  have hW := conjTranspose_witnessBasis_mul n
  have hμ : ∀ J : Fin n → Fin 4, 0 ≤ ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) :=
    fun J => Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
  have hl3 := one_lt_log_three
  have hL : 0 < Real.log 3 := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx := le_threshold hn
  have hL2 : 0 < Real.log 3 ^ 2 := pow_pos hL 2
  have hpos : 0 < 2000000 * Real.log 3 ^ 2 := by linarith
  have hm : max (2 * Real.log (1 / ε)) (Real.log 2) ≤
      2 * n * (1 / 2000 : ℝ) ^ 2 / Real.log 3 ^ 2 := by
    rw [show 2 * (n : ℝ) * (1 / 2000) ^ 2 / Real.log 3 ^ 2 =
      n / (2000000 * Real.log 3 ^ 2) by
        rw [div_eq_div_iff hL2.ne' hpos.ne']
        ring, le_div_iff₀ hpos]
    linarith
  have hw := typical_weight n (1 / 2000) (by norm_num)
  generalize hηdef : ∑ J : Fin n → Fin 4,
      (if Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) <
          ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6)
        then ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) else 0) = η at hw
  have hη1 : η ≤ ε ^ 2 := by
    refine hw.trans ?_
    have h1 : Real.exp (-(2 * Real.log (1 / ε))) = ε ^ 2 := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hε]
    rw [← h1]
    exact Real.exp_le_exp.mpr (by linarith [le_max_left (2 * Real.log (1 / ε)) (Real.log 2)])
  have hη2 : η ≤ 1 / 2 := by
    refine hw.trans ?_
    have h1 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [← h1]
    exact Real.exp_le_exp.mpr (by linarith [le_max_right (2 * Real.log (1 / ε)) (Real.log 2)])
  obtain ⟨Γ, hΓ, htrΓ, hlam, hP⟩ := exists_normalised_truncation (witnessBasis n)
    hW _ hμ (sum_prod_weight n) (Real.exp_pos _).le hηdef (by linarith)
  rw [← pairMarginal_rhoPow_eq] at hP
  have hη0 : 0 ≤ η := by
    rw [← hηdef]
    exact Finset.sum_nonneg fun J _ => by
      split_ifs
      exacts [hμ J, le_rfl]
  have hPε : purifiedDistance (pairMarginal cutAB (rhoPow n)) Γ ≤ ε := by
    refine hP.trans ?_
    calc Real.sqrt η ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hη1
      _ = ε := Real.sqrt_sq hε.le
  have hωsub : Subnormalised (pairMarginal cutAB (rhoPow n)) := by
    have h : (pairMarginal cutAB (rhoPow n)).PosSemidef ∧
        (pairMarginal cutAB (rhoPow n)).trace = (rhoPow n).trace :=
      posSemidef_pairMarginal cutAB (Or.inl rfl) (posSemidef_vecMulVec_self_star (statePow n))
    refine ⟨h.1, ?_⟩
    rw [h.2]
    show (rhoPow n).trace.re ≤ 1
    rw [trace_rhoPow, Complex.one_re]
  have hΓsub : Subnormalised Γ := ⟨hΓ, by rw [htrΓ, Complex.one_re]⟩
  refine ⟨Γ, hΓ, htrΓ, hPε, (traceDistance_le_purifiedDistance hωsub hΓsub).trans hPε,
    hlam.trans ?_⟩
  have hE := Real.exp_pos (-(n * rate))
  rw [div_le_iff₀ (by linarith)]
  have hn2 : Real.log 2 ≤ n / 2000 := by
    have h1 : Real.log 2 ≤ max (2 * Real.log (1 / ε)) (Real.log 2) := le_max_right _ _
    have h2 : 2000 ≤ 2000000 * Real.log 3 ^ 2 := by nlinarith
    have h3 : 2000 * Real.log 2 ≤ 2000000 * Real.log 3 ^ 2 *
        max (2 * Real.log (1 / ε)) (Real.log 2) :=
      calc 2000 * Real.log 2 ≤ 2000000 * Real.log 3 ^ 2 * Real.log 2 :=
            mul_le_mul_of_nonneg_right h2 hl2.le
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hpos.le
    linarith
  have h2c : 2 * Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) ≤
      Real.exp (-(n * rate)) := by
    have e2 : 2 * Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) =
        Real.exp (Real.log 2 + -(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [e2, rate]
    exact Real.exp_le_exp.mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hη2 hE.le]

theorem witness_smooth_entropy : WitnessSmoothEntropy := by
  intro ε hε n hn M hM
  obtain ⟨τ, hτ, htr, hP, hΔ, hlam⟩ := exists_flat_approximant hε hn
  have hmin : ((n * rate : ℝ) : EReal) ≤ minEntropy τ := by
    unfold minEntropy
    split_ifs with h
    · exact le_top
    · have hlog : Real.log (lamMax τ) ≤ -(n * rate) :=
        (Real.log_le_iff_le_exp (not_le.mp h)).mpr hlam
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hre : τ.trace.re = 1 := by rw [htr, Complex.one_re]
  have hsub : Subnormalised τ := ⟨hτ, hre.le⟩
  have hMeq : M = pairMarginal cutAB (rhoPow n) := by
    rcases hM with h | h
    · exact h
    · rw [Set.mem_singleton_iff.mp h, pairMarginal_cutAC_eq_cutAB]
  subst hMeq
  exact ⟨hmin.trans (le_iSup₂_of_le τ ⟨hτ, hre, hP⟩ le_rfl),
    hmin.trans (le_iSup₂_of_le τ ⟨hsub, hP⟩ le_rfl),
    hmin.trans (le_iSup₂_of_le τ ⟨hsub, hΔ⟩ le_rfl)⟩

end B0098
