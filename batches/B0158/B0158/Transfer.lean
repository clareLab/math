module

public import B0158.Quantitative
public import B0096.SpecialRealisation

@[expose] public section

namespace B0158

noncomputable section

open Filter Topology B0096

theorem tendsto_zero_of_mul_abs_le {d : ℕ → ℝ} {C : ℝ}
    (h : ∀ N : ℕ, ∀ᶠ j in atTop, (N : ℝ) * |d j| ≤ C) : Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  have h1 : C < N * ε := by rwa [div_lt_iff₀ hε] at hN
  filter_upwards [h N] with j hj
  rw [Real.dist_eq, sub_zero]
  exact lt_of_mul_lt_mul_left (hj.trans_lt h1) (Nat.cast_nonneg N)

theorem homologyGrowthTransfer : Statements.HomologyGrowthTransfer := by
  intro r V _ _ L hL hfree horb hloc
  obtain ⟨hfin, hbound⟩ := quantitativeTransfer r V L hL hfree horb hloc
  obtain ⟨S, hS1, hS⟩ := specialRealisation r V L hL hfree horb hloc
  refine ⟨hfin, S, hS1, fun Γ' _ _ => ?_⟩
  obtain ⟨hcube, -, -, hformula⟩ := hS Γ'
  refine ⟨hcube, fun p hp Λ hΛ => ?_, hbound Γ', fun U hn hf hU k _ q hq => ?_, hformula⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact exists_residualChain hL Γ' hfree horb hloc Λ hΛ p
  · exact tendsto_zero_of_mul_abs_le fun N =>
      (hU N).mono fun j hj => @hbound Γ' _ _ (U j) (hn j) (hf j) N hj k _ q hq

end

end B0158
