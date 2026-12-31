module

public import B0135.Entropy.Measure

@[expose] public section

namespace B0135

open Filter MeasureTheory

theorem relMeasureEntropyOn_le_relMeasureEntropyOn_of_add {Γ Γ' A B A' : Type*} [Group Γ]
    [Group Γ'] [MeasurableSpace A] [MeasurableSpace B] (V : ℕ → Type*) [∀ j, MulAction Γ (V j)]
    (V' : ℕ → Type*) [∀ j, MulAction Γ' (V' j)] (μ : Measure (Γ → A)) (μ' : Measure (Γ' → B))
    (q : A → A') (q' : B → A')
    (h : ∀ (W' : Finset Γ') (ε' : ℝ), 0 < ε' → ∀ η : ℝ, 0 < η →
      ∃ (W : Finset Γ) (ε : ℝ), 0 < ε ∧ ∀ᶠ j in atTop,
        logCard ((fun φ : V j → A => q ∘ φ) '' measureMicrostatesOn (V j) μ W ε).ncard /
          (Nat.card (V j) : EReal) ≤ (η : EReal) +
        logCard ((fun φ : V' j → B => q' ∘ φ) '' measureMicrostatesOn (V' j) μ' W' ε').ncard /
          (Nat.card (V' j) : EReal)) :
    relMeasureEntropyOn V μ q ≤ relMeasureEntropyOn V' μ' q' := by
  rw [relMeasureEntropyOn_eq, relMeasureEntropyOn_eq]
  refine le_iInf fun W' => le_iInf fun ε' => le_iInf fun hε' => ?_
  refine ereal_le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨W, ε, hε, hj⟩ := h W' ε' hε' η hη
  exact (iInf_le _ W).trans ((iInf_le _ ε).trans ((iInf_le _ hε).trans
    ((limsup_le_limsup hj).trans (limsup_const_add_le η _))))

theorem logCard_div_le_add_of_le_two_mul {N M n : ℕ} (hn : 0 < n) {η : ℝ}
    (hη : Real.log 2 / n ≤ η) (h : N ≤ 2 * M) :
    logCard N / (n : EReal) ≤ (η : EReal) + logCard M / (n : EReal) := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · rw [h0, logCard_zero_div n hn.ne']
    exact bot_le
  have hM : 0 < M := by omega
  rw [logCard_div_eq h0.ne', logCard_div_eq hM.ne', ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hlog : Real.log N ≤ Real.log 2 + Real.log M := by
    rw [← Real.log_mul (by norm_num) (by exact_mod_cast hM.ne')]
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc Real.log N / n ≤ (Real.log 2 + Real.log M) / n := div_le_div_of_nonneg_right hlog hn'.le
    _ = Real.log 2 / n + Real.log M / n := add_div _ _ _
    _ ≤ η + Real.log M / n := by linarith

end B0135
