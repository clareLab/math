module

public import B0085.Chain
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0085

open Matrix Statements
open scoped ComplexOrder Kronecker

theorem chainSlack_nonneg {ε : ℝ} (hε : 0 ≤ ε) : ∀ m, 0 ≤ chainSlack ε m
  | 0 => le_rfl
  | m + 1 => add_nonneg (chainSlack_nonneg hε m) (Real.sqrt_nonneg _)

section Slack

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {k : ℕ} {S : Fin k → Finset κ} {W : Matrix E E ℂ} {c : Fin k → ℝ}
  {ρ : Matrix (E × IdxIn d (Finset.univ : Finset κ)) (E × IdxIn d (Finset.univ : Finset κ)) ℂ}

theorem frobeniusNorm_chain_defect_le (hS : Antitone S) (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace.re = 1) (hW : W.PosSemidef) (hc : ∀ j, 0 < c j) {ε : ℝ} (hε : 0 ≤ ε)
    (ρ' : (j : Fin k) → Matrix (E × IdxIn d (S j)) (E × IdxIn d (S j)) ℂ)
    (hρ' : ∀ j, (ρ' j).PosSemidef ∧ (ρ' j).trace.re ≤ 1 ∧
      purifiedDistance (partialTrace (Finset.subset_univ (S j)) ρ) (ρ' j) ≤ ε)
    (hDρ' : ∀ j, (boundOp S W c j - ρ' j).PosSemidef) :
    ∀ m, m ≤ k → frobeniusNorm ((1 - chainProduct S W c ρ m) * hρ.1.cfc Real.sqrt) ≤
      chainSlack ε m
  | 0 => fun _ => by
    rw [chainProduct, sub_self, Matrix.zero_mul]
    simp [frobeniusNorm, chainSlack]
  | m + 1 => fun hmk => by
    have hm : m < k := hmk
    have ih := frobeniusNorm_chain_defect_le hS hρ hρ1 hW hc hε ρ' hρ' hDρ' m hm.le
    set A := hρ.1.cfc Real.sqrt with hA
    set G := chainProduct S W c ρ m with hG
    set F := chainFilter S W c ρ m hm with hF
    set L := liftOp (Finset.subset_univ (S ⟨m, hm⟩)) F with hL
    have hτ := posSemidef_partialTrace (Finset.subset_univ (S ⟨m, hm⟩))
      (posSemidef_chainState (S := S) (W := W) (c := c) hρ m)
    have hDm := posSemidef_boundOp (d := d) (S := S) hW (fun j => (hc j).le) ⟨m, hm⟩
    have hAA : A * Aᴴ = ρ := cfc_sqrt_mul_conjTranspose hρ
    have hA1 : frobeniusNorm A = 1 := frobeniusNorm_cfc_sqrt hρ hρ1
    have esplit : (1 - chainProduct S W c ρ (m + 1)) * A = (1 - G) * A + (1 - L) * (G * A) := by
      rw [chainProduct_succ S W c ρ m hm]
      noncomm_ring
    have hLsub : 1 - L = liftOp (Finset.subset_univ (S ⟨m, hm⟩)) (1 - F) := by
      rw [liftOp_sub, liftOp_one]
    have hstate : chainState S W c ρ m = G * (A * Aᴴ) * Gᴴ := by
      rw [hAA]
      rfl
    set P := excessProjection (partialTrace (Finset.subset_univ (S ⟨m, hm⟩))
      (chainState S W c ρ m)) (boundOp S W c ⟨m, hm⟩) with hP
    have hPpsd : P.PosSemidef := posSemidef_excessProjection hτ hDm
    have hP1 : (1 - Pᴴ * P).PosSemidef := posSemidef_one_sub_excessProjection hτ hDm
    have hq1 : frobeniusNorm ((1 - L) * (G * A)) ^ 2 ≤ (excessPart
        (partialTrace (Finset.subset_univ (S ⟨m, hm⟩)) (chainState S W c ρ m))
        (boundOp S W c ⟨m, hm⟩)).trace.re := by
      rw [frobeniusNorm_sq_eq_re_trace']
      have e1 : (1 - L) * (G * A) * ((1 - L) * (G * A))ᴴ =
          (1 - L) * chainState S W c ρ m * (1 - L)ᴴ := by
        rw [hstate, conjTranspose_mul, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [e1, hLsub, ← trace_partialTrace (Finset.subset_univ (S ⟨m, hm⟩)),
        partialTrace_liftOp_conj]
      exact re_trace_filter_defect_le hτ hDm
    have hq2 : (excessPart (partialTrace (Finset.subset_univ (S ⟨m, hm⟩)) (chainState S W c ρ m))
        (boundOp S W c ⟨m, hm⟩)).trace.re ≤ 2 * Real.sqrt 2 * ε + 2 * chainSlack ε m := by
      rw [trace_excessPart hτ hDm]
      have h1 := re_trace_nonneg_of_mul hPpsd (hDρ' ⟨m, hm⟩)
      have h2 : (liftOp (Finset.subset_univ (S ⟨m, hm⟩)) P *
          (G * (A * Aᴴ) * Gᴴ - A * Aᴴ)).trace.re ≤ 2 * frobeniusNorm ((1 - G) * A) :=
        re_trace_mul_conj_sub_le (posSemidef_one_sub_liftOp _ hP1)
          (posSemidef_one_sub_chainProduct hρ hW (fun j => (hc j).le) m) hA1
      have hρm := posSemidef_partialTrace (Finset.subset_univ (S ⟨m, hm⟩)) hρ
      have hρm1 : (partialTrace (Finset.subset_univ (S ⟨m, hm⟩)) ρ).trace.re = 1 := by
        rw [trace_partialTrace, hρ1]
      obtain ⟨h4a, h4b, h4c⟩ := hρ' ⟨m, hm⟩
      have h3 := re_trace_mul_sub_le_of_purifiedDistance hρm h4a hρm1 h4b hε h4c hPpsd hP1
      have e2 : (P * (partialTrace (Finset.subset_univ (S ⟨m, hm⟩)) (chainState S W c ρ m) -
          partialTrace (Finset.subset_univ (S ⟨m, hm⟩)) ρ)).trace =
          (liftOp (Finset.subset_univ (S ⟨m, hm⟩)) P *
            (G * (A * Aᴴ) * Gᴴ - A * Aᴴ)).trace := by
        rw [← partialTrace_sub, ← trace_liftOp_mul, hstate, hAA]
      have e3 : P * (partialTrace (Finset.subset_univ (S ⟨m, hm⟩)) (chainState S W c ρ m) -
          boundOp S W c ⟨m, hm⟩) =
          P * (partialTrace (Finset.subset_univ (S ⟨m, hm⟩)) (chainState S W c ρ m) -
            partialTrace (Finset.subset_univ (S ⟨m, hm⟩)) ρ) +
          P * (partialTrace (Finset.subset_univ (S ⟨m, hm⟩)) ρ - ρ' ⟨m, hm⟩) -
          P * (boundOp S W c ⟨m, hm⟩ - ρ' ⟨m, hm⟩) := by
        noncomm_ring
      rw [e3, trace_sub, trace_add, Complex.sub_re, Complex.add_re, e2]
      linarith
    have hq : frobeniusNorm ((1 - L) * (G * A)) ≤
        Real.sqrt (2 * Real.sqrt 2 * ε + 2 * chainSlack ε m) := by
      calc frobeniusNorm ((1 - L) * (G * A))
          = Real.sqrt (frobeniusNorm ((1 - L) * (G * A)) ^ 2) :=
            (Real.sqrt_sq (frobeniusNorm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * Real.sqrt 2 * ε + 2 * chainSlack ε m) :=
            Real.sqrt_le_sqrt (hq1.trans hq2)
    calc frobeniusNorm ((1 - chainProduct S W c ρ (m + 1)) * A)
        = frobeniusNorm ((1 - G) * A + (1 - L) * (G * A)) := by rw [esplit]
      _ ≤ frobeniusNorm ((1 - G) * A) + frobeniusNorm ((1 - L) * (G * A)) :=
          frobeniusNorm_add_le _ _
      _ ≤ chainSlack ε m + Real.sqrt (2 * Real.sqrt 2 * ε + 2 * chainSlack ε m) :=
          add_le_add ih hq
      _ = chainSlack ε (m + 1) := rfl

end Slack

section Main

theorem kronecker_sub_eq {E X : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
    (c : ℝ) (W μ : Matrix E E ℂ) (R : Matrix (E × X) (E × X) ℂ) :
    (c : ℂ) • (W ⊗ₖ (1 : Matrix X X ℂ)) - R =
      c • ((W - μ) ⊗ₖ (1 : Matrix X X ℂ)) + (c • (μ ⊗ₖ (1 : Matrix X X ℂ)) - R) := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul, Complex.real_smul]
  ring

theorem chain_smoothing : ChainSmoothing := by
  intro κ _ _ d dE k S ε ρ ρ' μ h hS hε hρ hρ1 hρ' hμ hslack
  set e := fullEquiv (Fin dE) d with he
  set ρu := ρ.submatrix e e with hρudef
  have hρu : ρu.PosSemidef := (posSemidef_submatrix_equiv e).mpr hρ
  have hρu1 : ρu.trace.re = 1 := by rw [hρudef, trace_submatrix_equiv]; exact hρ1
  set W := ∑ j, μ j with hWdef
  have hW : W.PosSemidef := posSemidef_sum _ fun j _ => (hμ j).1
  set c : Fin k → ℝ := fun j => Real.exp (-(h j)) with hcdef
  have hc : ∀ j, 0 < c j := fun j => Real.exp_pos _
  have hDρ' : ∀ j, (boundOp S W c j - ρ' j).PosSemidef := by
    intro j
    have hWj : (W - μ j).PosSemidef := by
      have e1 : W - μ j = ∑ i ∈ Finset.univ.erase j, μ i := by
        rw [hWdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
      rw [e1]
      exact posSemidef_sum _ fun i _ => (hμ i).1
    have h1 := (posSemidef_kronecker_one (X := IdxIn d (S j)) hWj).smul (hc j).le
    rw [boundOp, kronecker_sub_eq (c j) W (μ j) (ρ' j)]
    exact h1.add (hμ j).2.2
  have hρ'u : ∀ j, (ρ' j).PosSemidef ∧ (ρ' j).trace.re ≤ 1 ∧
      purifiedDistance (partialTrace (Finset.subset_univ (S j)) ρu) (ρ' j) ≤ ε := by
    intro j
    rw [← marginalOn_eq_partialTrace]
    exact hρ' j
  set ek := chainSlack ε k with hek
  have hek0 : 0 ≤ ek := chainSlack_nonneg hε k
  have hdef := frobeniusNorm_chain_defect_le hS hρu hρu1 hW hc hε ρ' hρ'u hDρ' k le_rfl
  set A := hρu.1.cfc Real.sqrt with hA
  set G := chainProduct S W c ρu k with hG
  have hAA : A * Aᴴ = ρu := cfc_sqrt_mul_conjTranspose hρu
  have hA1 : frobeniusNorm A = 1 := frobeniusNorm_cfc_sqrt hρu hρu1
  have hGc := posSemidef_one_sub_chainProduct (S := S) (W := W) (c := c) hρu hW
    (fun j => (hc j).le) k
  have hre : 1 - ek ≤ (Aᴴ * (G * A)).trace.re := by
    have e1 : Aᴴ * (G * A) = Aᴴ * A - Aᴴ * ((1 - G) * A) := by noncomm_ring
    rw [e1, trace_sub, Complex.sub_re]
    have h1 : (Aᴴ * A).trace.re = 1 := by rw [← frobeniusNorm_sq_eq_re_trace, hA1, one_pow]
    have h2 := norm_trace_mul_le Aᴴ ((1 - G) * A)
    rw [frobeniusNorm_conjTranspose, hA1, one_mul] at h2
    have h3 := Complex.re_le_norm ((Aᴴ * ((1 - G) * A)).trace)
    linarith
  set τ := chainState S W c ρu k with hτ
  have hτGA : τ = (G * A) * (G * A)ᴴ := by
    have hτG : τ = G * ρu * Gᴴ := rfl
    rw [hτG, ← hAA, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hτpsd : τ.PosSemidef := posSemidef_chainState hρu k
  set t := τ.trace.re with ht
  have htGA : t = frobeniusNorm (G * A) ^ 2 := by
    rw [ht, hτGA, frobeniusNorm_sq_eq_re_trace']
  have ht1 : t ≤ 1 := by
    rw [htGA, ← hA1]
    have h1 := frobeniusNorm_mul_le_left hGc A
    nlinarith [frobeniusNorm_nonneg (G * A), frobeniusNorm_nonneg A]
  have hlow : 1 - ek ≤ frobeniusNorm (G * A) := by
    have h1 := norm_trace_mul_le Aᴴ (G * A)
    rw [frobeniusNorm_conjTranspose, hA1, one_mul] at h1
    exact hre.trans ((Complex.re_le_norm _).trans h1)
  have hek1 : 0 < 1 - ek := by linarith
  have htlow : (1 - ek) ^ 2 ≤ t := by
    rw [htGA]
    exact pow_le_pow_left₀ hek1.le hlow 2
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) htlow
  set σu := (t⁻¹ : ℝ) • τ with hσu
  have hσupsd : σu.PosSemidef := hτpsd.smul (inv_nonneg.mpr ht0.le)
  have hσu1 : σu.trace.re = 1 := by
    rw [hσu, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, ← ht, inv_mul_cancel₀ ht0.ne']
  have hB : ((Real.sqrt t⁻¹ : ℝ) : ℂ) • (G * A) * (((Real.sqrt t⁻¹ : ℝ) : ℂ) • (G * A))ᴴ = σu := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.mpr ht0.le), ← hτGA, hσu, ofReal_smul_eq]
  have hF : 1 - ek ≤ fidelity ρu σu := by
    have h1 := norm_trace_le_fidelity hρu hσupsd hAA hB
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
    have h2 : 1 ≤ Real.sqrt t⁻¹ := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (one_le_inv_iff₀.mpr ⟨ht0, ht1⟩)
    have h3 := (Complex.re_le_norm (Aᴴ * (G * A)).trace)
    nlinarith [norm_nonneg (Aᴴ * (G * A)).trace]
  set σ := σu.submatrix e.symm e.symm with hσdef
  have hσe : σ.submatrix e e = σu := by
    rw [hσdef, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hσpsd : σ.PosSemidef := (posSemidef_submatrix_equiv e.symm).mpr hσupsd
  refine ⟨σ, hσpsd, ?_, ?_, ?_⟩
  · rw [hσdef, trace_submatrix_equiv]
    exact hσu1
  · rw [← purifiedDistance_submatrix e hρ hσpsd, hσe]
    refine purifiedDistance_le_of_fidelity hρu1 (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by nlinarith)]
    nlinarith [fidelity_nonneg hρu hσupsd]
  · intro j
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) j.2
    have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hbound := posSemidef_boundOp_sub_chainState hS hρu hW hc k le_rfl j j.2
    rw [marginalOn_eq_partialTrace, hσe]
    have hlog : h j - Real.log k + 2 * Real.log (1 - ek) ≤ h j - Real.log k + Real.log t := by
      have h1 : 2 * Real.log (1 - ek) = Real.log ((1 - ek) ^ 2) := by
        rw [Real.log_pow]
        push_cast
        ring
      rw [h1]
      linarith [Real.log_le_log (by positivity) htlow]
    refine (EReal.coe_le_coe_iff.mpr hlog).trans (le_condMinEntropy ?_)
    refine ⟨((k : ℝ)⁻¹ : ℝ) • W, hW.smul (inv_nonneg.mpr hkr.le), ?_, ?_⟩
    · rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul, hWdef, trace_sum, Complex.re_sum]
      have h1 : ∑ i, (μ i).trace.re ≤ k := by
        calc ∑ i, (μ i).trace.re ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hμ i).2.1
          _ = k := by simp
      rw [inv_mul_le_iff₀ hkr, mul_one]
      exact h1
    · have hp : partialTrace (Finset.subset_univ (S j)) σu =
          t⁻¹ • partialTrace (Finset.subset_univ (S j)) τ := by
        rw [hσu, ← ofReal_smul_eq, partialTrace_smul, ofReal_smul_eq]
      have hcoef : Real.exp (-(h j - Real.log k + Real.log t)) * (k : ℝ)⁻¹ = t⁻¹ * c j := by
        rw [show -(h j - Real.log k + Real.log t) = -h j + Real.log k + -Real.log t by ring,
          Real.exp_add, Real.exp_add, Real.exp_log hkr, Real.exp_neg (Real.log t),
          Real.exp_log ht0]
        simp only [hcdef]
        calc Real.exp (-h j) * k * t⁻¹ * (k : ℝ)⁻¹ = Real.exp (-h j) * t⁻¹ * (k * (k : ℝ)⁻¹) := by
              ring
          _ = t⁻¹ * Real.exp (-h j) := by rw [mul_inv_cancel₀ hkr.ne', mul_one, mul_comm]
      have e1 : Real.exp (-(h j - Real.log k + Real.log t)) • ((((k : ℝ)⁻¹ : ℝ) • W) ⊗ₖ
          (1 : Matrix (IdxIn d (S j)) (IdxIn d (S j)) ℂ)) - partialTrace (Finset.subset_univ (S j))
            σu = t⁻¹ • (boundOp S W c j - partialTrace (Finset.subset_univ (S j)) τ) := by
        rw [hp, smul_kronecker, smul_smul, hcoef, boundOp, ofReal_smul_eq, smul_sub, smul_smul]
      rw [e1]
      exact hbound.smul (inv_nonneg.mpr ht0.le)

end Main

end B0085
