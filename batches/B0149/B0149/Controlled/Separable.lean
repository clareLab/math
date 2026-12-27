module

public import B0149.Controlled.Witness

@[expose] public section

namespace B0149

open Matrix B0059 B0059.Statements Statements
open scoped Kronecker

noncomputable section

variable {J B : Type} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]

omit [DecidableEq J] [DecidableEq B] in
theorem trace_gram_kronecker (P : Matrix J J ℂ) (Q : Matrix B B ℂ) :
    (1 / (Fintype.card (J × B) : ℂ)) * ∑ a, ((Pᴴ * P) ⊗ₖ (Qᴴ * Q)) a a =
      (productTrace P Q : ℂ) := by
  have hP : ∑ j, (Pᴴ * P) j j = (frobeniusNormSq P : ℂ) := by
    rw [frobeniusNormSq_eq_trace]
    rfl
  have hQ : ∑ w, (Qᴴ * Q) w w = (frobeniusNormSq Q : ℂ) := by
    rw [frobeniusNormSq_eq_trace]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [kronecker_apply]
  rw [← Finset.sum_mul_sum, hP, hQ, productTrace, Fintype.card_prod]
  push_cast
  ring

theorem separableWitness_sepStar [Nonempty J] [Nonempty B] {V : J → Matrix B B ℂ}
    (hV1 : ∀ j, (V j)ᴴ * V j = 1) (hV2 : ∀ j k, j ≠ k → ((V j)ᴴ * V k).trace = 0)
    {G : Op (J × B)} (hG : IsSEPStar G) : ‖separableWitness V G‖ ≤ 1 := by
  obtain ⟨r, P, Q, s, hs, hsum, hGX⟩ := hG
  have hterm : ∀ i, separableWitness V
      (fun X => (s i : ℂ) • ∑ l, (P i l ⊗ₖ Q i l) * X * (P i l ⊗ₖ Q i l)ᴴ) =
        (s i : ℂ) * ∑ l, ((overlapValue V (P i l) (Q i l) - productTrace (P i l) (Q i l) : ℝ) :
          ℂ) := by
    intro i
    rw [(isSumLinear_separableWitness V).map_smul, (isSumLinear_separableWitness V).map_sum]
    simp only [separableWitness_ad_kronecker]
  have h1 := (isSumLinear_separableWitness V).map_hasSum hGX
  simp only [hterm] at h1
  have hc0 : (Fintype.card (J × B) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnu : HasSum (fun i => ∑ l, productTrace (P i l) (Q i l)) 1 := by
    have h2 := (hasSum_sum (s := Finset.univ) fun (a : J × B) _ =>
      hasSum_apply hsum a a).mul_left (1 / (Fintype.card (J × B) : ℂ))
    have e1 : ∀ i, (1 / (Fintype.card (J × B) : ℂ)) * ∑ a ∈ Finset.univ,
        (∑ l, ((P i l)ᴴ * P i l) ⊗ₖ ((Q i l)ᴴ * Q i l)) a a =
          ((∑ l, productTrace (P i l) (Q i l) : ℝ) : ℂ) := by
      intro i
      simp only [Matrix.sum_apply]
      rw [Finset.sum_comm, Finset.mul_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun l _ => trace_gram_kronecker (P i l) (Q i l)
    have e2 : (1 / (Fintype.card (J × B) : ℂ)) * ∑ a ∈ Finset.univ,
        (1 : Matrix (J × B) (J × B) ℂ) a a = ((1 : ℝ) : ℂ) := by
      simp only [Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [one_div_mul_cancel hc0, Complex.ofReal_one]
    simp only [e1, e2] at h2
    exact Complex.hasSum_ofReal.mp h2
  have hg : ∀ i, 0 ≤ ∑ l, productTrace (P i l) (Q i l) :=
    fun i => Finset.sum_nonneg fun l _ => productTrace_nonneg _ _
  refine norm_le_one_of_majorant hg (fun F => sum_le_hasSum F (fun i _ => hg i) hnu)
    (fun i => ?_) h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs]
  calc |s i| * |∑ l, (overlapValue V (P i l) (Q i l) - productTrace (P i l) (Q i l))|
      ≤ 1 * ∑ l, productTrace (P i l) (Q i l) :=
        mul_le_mul (hs i) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun l _ => abs_separableWitness_le hV1 hV2 _ _)) (abs_nonneg _)
          zero_le_one
    _ = ∑ l, productTrace (P i l) (Q i l) := one_mul _

theorem controlled_lower_sepStar [Nonempty J] [Nonempty B] {V : J → Matrix B B ℂ}
    (hV1 : ∀ j, (V j)ᴴ * V j = 1) (hV2 : ∀ j k, j ≠ k → ((V j)ᴴ * V k).trace = 0)
    (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Op (J × B)) (hG : ∀ t, IsSEPStar (G t))
    (hdec : ∀ X, controlledUnitary V * X * (controlledUnitary V)ᴴ = ∑ t, (c t : ℂ) • G t X) :
    2 * (Fintype.card J : ℝ) - 1 ≤ ∑ t, |c t| :=
  cost_ge (isSumLinear_separableWitness V) IsSEPStar
    (fun _ h => separableWitness_sepStar hV1 hV2 h) (separableWitness_controlledUnitary hV1) c G hG
    hdec

end

end B0149
