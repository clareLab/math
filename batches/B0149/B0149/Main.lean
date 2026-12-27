module

public import B0149.Controlled.Separable
public import B0149.Controlled.Protocol
public import B0149.Qutrit.Correlation
public import B0149.Qutrit.Local
public import B0149.Qutrit.NormBound
public import B0149.Qutrit.Upper

@[expose] public section

namespace B0149

open Matrix Statements

theorem controlled_unitary_costs : ControlledUnitaryCosts := by
  intro J B _ _ _ _ _ _ V hV1
  exact ⟨controlled_upper V hV1,
    fun hV2 m c G hG hdec => controlled_lower_sepStar hV1 hV2 m c G hG hdec⟩

theorem qutrit_controlled_costs : QutritControlledCosts := by
  refine ⟨?_, fun m c G hG hdec => ?_, qutrit_lower_loStar, qutrit_upper_loStar⟩
  · obtain ⟨m, c, Λ, hΛ, hdec, hsum⟩ := controlled_upper qutritTargets qutritTargets_unitary
    refine ⟨m, c, Λ, hΛ, hdec, ?_⟩
    rw [hsum, Fintype.card_fin]
    norm_num
  · have h := controlled_lower_sepStar qutritTargets_unitary qutritTargets_orthogonal m c G hG
      hdec
    rw [Fintype.card_fin] at h
    norm_num at h
    linarith

theorem qutrit_combination_norm_bound (p : Fin 3 → ℂ) :
    ∃ v : Fin 3 → ℂ, ∑ j, ‖v j‖ ^ 2 = 1 ∧
      14 / 25 * (∑ j, ‖p j‖) ^ 2 ≤
        ∑ i, ‖((p 0 • 1 + p 1 • shiftX + p 2 • phaseZ) *ᵥ v) i‖ ^ 2 := by
  obtain ⟨v, hv, h⟩ := exists_unit_vector_qutritCombination p
  have e : qutritCombination p = p 0 • 1 + p 1 • shiftX + p 2 • phaseZ := by
    simp only [qutritCombination, Fin.sum_univ_three, qutritTargets, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [← e]
  exact ⟨v, hv, h⟩

open scoped ComplexOrder in
theorem correlation_phase_bound (ι : Type) [Fintype ι] (W : Matrix ι (Fin 3) ℂ)
    (Q : Matrix (Fin 3) (Fin 3) ℂ) (c : ℝ)
    (hz : ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) → (star z ⬝ᵥ (Q *ᵥ z)).re ≤ c) :
    (Q.PosSemidef → (∀ j, ∑ k, ‖W k j‖ ^ 2 ≤ 1) → (Wᴴ * W * Q).trace.re ≤ c) ∧
    (Q.IsHermitian → (∀ j, ∑ k, ‖W k j‖ ^ 2 = 1) → (Wᴴ * W * Q).trace.re ≤ c) := by
  exact ⟨fun hQ hcol => correlation_bound_posSemidef W Q c hz hQ hcol,
    fun hQ hcol => correlation_bound_isHermitian W Q c hz hQ hcol⟩

end B0149
