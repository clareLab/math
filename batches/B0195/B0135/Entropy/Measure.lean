module

public import B0135.Entropy.Basic

@[expose] public section

namespace B0135

open Filter MeasureTheory

def measureMicrostatesOn {Γ A : Type*} [Group Γ] [MeasurableSpace A] (V : Type*)
    [MulAction Γ V] (μ : Measure (Γ → A)) (W : Finset Γ) (ε : ℝ) : Set (V → A) :=
  {φ | ∀ a : W → A, |frequencyOn φ W a - (μ (cylinder W a)).toReal| < ε}

theorem relMeasureEntropyOn_eq {Γ A A' : Type*} [Group Γ] [MeasurableSpace A]
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] (μ : Measure (Γ → A)) (q : A → A') :
    relMeasureEntropyOn V μ q = ⨅ (W : Finset Γ) (ε : ℝ) (_ : 0 < ε), limsup (fun j =>
      logCard ((fun φ : V j → A => q ∘ φ) '' measureMicrostatesOn (V j) μ W ε).ncard /
        (Nat.card (V j) : EReal)) atTop :=
  rfl

theorem relMeasureEntropyOn_le_relMeasureEntropyOn {Γ Γ' A B A' : Type*} [Group Γ] [Group Γ']
    [MeasurableSpace A] [MeasurableSpace B] (V : ℕ → Type*) [∀ j, MulAction Γ (V j)]
    (V' : ℕ → Type*) [∀ j, MulAction Γ' (V' j)] (μ : Measure (Γ → A)) (μ' : Measure (Γ' → B))
    (q : A → A') (q' : B → A')
    (h : ∀ (W' : Finset Γ') (ε' : ℝ), 0 < ε' → ∃ (W : Finset Γ) (ε : ℝ), 0 < ε ∧
      ∀ᶠ j in atTop,
        logCard ((fun φ : V j → A => q ∘ φ) '' measureMicrostatesOn (V j) μ W ε).ncard /
          (Nat.card (V j) : EReal) ≤
        logCard ((fun φ : V' j → B => q' ∘ φ) '' measureMicrostatesOn (V' j) μ' W' ε').ncard /
          (Nat.card (V' j) : EReal)) :
    relMeasureEntropyOn V μ q ≤ relMeasureEntropyOn V' μ' q' := by
  rw [relMeasureEntropyOn_eq, relMeasureEntropyOn_eq]
  refine le_iInf fun W' => le_iInf fun ε' => le_iInf fun hε' => ?_
  obtain ⟨W, ε, hε, hj⟩ := h W' ε' hε'
  exact (iInf_le _ W).trans ((iInf_le _ ε).trans ((iInf_le _ hε).trans (limsup_le_limsup hj)))

theorem logCard_div_le_of_pow_le {N0 NV m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : N0 ^ m ≤ NV) :
    logCard N0 / (n : EReal) ≤ logCard NV / ((m * n : ℕ) : EReal) := by
  rcases Nat.eq_zero_or_pos N0 with h0 | h0
  · rw [h0, logCard_zero_div n hn.ne']
    exact bot_le
  · have hNV : 0 < NV := lt_of_lt_of_le (pow_pos h0 m) h
    rw [logCard_div_eq h0.ne', logCard_div_eq hNV.ne', EReal.coe_le_coe_iff]
    have hlog : (m : ℝ) * Real.log N0 ≤ Real.log NV := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast pow_pos h0 m) (by exact_mod_cast h)
    rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast Nat.mul_pos hm hn)]
    push_cast
    have := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith

variable {A : Type*} [MeasurableSpace A]

theorem measurableSet_cylinder [MeasurableSingletonClass A] {Γ : Type*} (W : Finset Γ)
    (a : W → A) : MeasurableSet (cylinder W a) := by
  have : cylinder W a = ⋂ w : W, (fun x : Γ → A => x w) ⁻¹' {a w} := by
    ext x
    simp [cylinder]
  rw [this]
  exact MeasurableSet.iInter fun w => measurable_pi_apply _ (measurableSet_singleton _)

theorem measurable_shift {Γ : Type*} [Group Γ] (g : Γ) :
    Measurable (shift g : (Γ → A) → Γ → A) :=
  measurable_pi_iff.2 fun h => measurable_pi_apply (g⁻¹ * h)

end B0135
