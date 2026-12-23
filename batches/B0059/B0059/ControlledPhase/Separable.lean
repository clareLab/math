module

public import B0059.ControlledPhase.Witness

@[expose] public section

namespace B0059

open Matrix Statements
open scoped Kronecker

noncomputable section

theorem trace_gram_kron (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix Target Target ℂ) :
    (1 / 256 : ℂ) * ∑ a, ((Pᴴ * P) ⊗ₖ (Qᴴ * Q)) a a = (productTrace P Q : ℂ) := by
  have hP : ∑ j, (Pᴴ * P) j j = ((∑ i, ∑ j, ‖P i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_apply, star_mul_self_eq]
  have hQ : ∑ w, (Qᴴ * Q) w w = ((∑ v, ∑ w, ‖Q v w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [conjTranspose_apply, star_mul_self_eq]
  rw [Fintype.sum_prod_type]
  simp only [kronecker_apply]
  rw [← Finset.sum_mul_sum, hP, hQ, productTrace, normA, normB]
  push_cast
  ring

theorem witness_sepStar {G : Op (Fin 4 × Target)} (hG : IsSEPStar G) : ‖witness G‖ ≤ 1 := by
  obtain ⟨r, P, Q, s, hs, hsum, hGX⟩ := hG
  have hterm : ∀ i, witness (fun X => (s i : ℂ) • ∑ l, (P i l ⊗ₖ Q i l) * X * (P i l ⊗ₖ Q i l)ᴴ) =
      (s i : ℂ) * ∑ l, ((phaseOverlap (P i l) (Q i l) - productTrace (P i l) (Q i l) : ℝ) : ℂ) := by
    intro i
    rw [witness_isSumLinear.map_smul, witness_isSumLinear.map_sum]
    simp only [witness_ad]
  have h1 := witness_isSumLinear.map_hasSum hGX
  simp only [hterm] at h1
  have hnu : HasSum (fun i => ∑ l, productTrace (P i l) (Q i l)) 1 := by
    have h2 := (hasSum_sum (s := Finset.univ) fun (a : Fin 4 × Target) _ =>
      hasSum_apply hsum a a).mul_left (1 / 256 : ℂ)
    have e1 : ∀ i, (1 / 256 : ℂ) * ∑ a ∈ Finset.univ,
        (∑ l, ((P i l)ᴴ * P i l) ⊗ₖ ((Q i l)ᴴ * Q i l)) a a =
          ((∑ l, productTrace (P i l) (Q i l) : ℝ) : ℂ) := by
      intro i
      simp only [Matrix.sum_apply]
      rw [Finset.sum_comm, Finset.mul_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun l _ => trace_gram_kron (P i l) (Q i l)
    have e2 : (1 / 256 : ℂ) * ∑ a ∈ Finset.univ,
        (1 : Matrix (Fin 4 × Target) (Fin 4 × Target) ℂ) a a = ((1 : ℝ) : ℂ) := by
      simp only [Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fun, nsmul_eq_mul]
      norm_num
    simp only [e1, e2] at h2
    exact Complex.hasSum_ofReal.mp h2
  have hg : ∀ i, 0 ≤ ∑ l, productTrace (P i l) (Q i l) :=
    fun i => Finset.sum_nonneg fun l _ => mul_nonneg (normA_nonneg _) (normB_nonneg _)
  refine norm_le_one_of_majorant hg (fun F => sum_le_hasSum F (fun i _ => hg i) hnu)
    (fun i => ?_) h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs]
  calc |s i| * |∑ l, (phaseOverlap (P i l) (Q i l) - productTrace (P i l) (Q i l))|
      ≤ 1 * ∑ l, productTrace (P i l) (Q i l) :=
        mul_le_mul (hs i) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun l _ => abs_witness_ad_le _ _)) (abs_nonneg _) zero_le_one
    _ = ∑ l, productTrace (P i l) (Q i l) := one_mul _

theorem phase_lower_sepStar (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Op (Fin 4 × Target))
    (hG : ∀ t, IsSEPStar (G t))
    (hdec : ∀ X, controlledPhase * X * controlledPhaseᴴ = ∑ t, (c t : ℂ) • G t X) :
    7 ≤ ∑ t, |c t| :=
  cost_ge witness_isSumLinear IsSEPStar (fun _ h => witness_sepStar h)
    (by rw [witness_controlledPhase]; norm_num) c G hG hdec

end

end B0059
