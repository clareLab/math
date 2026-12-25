module

public import B0109.ControlledPhaseDecomposition
public import B0109.Overlap
public import B0109.SeparableDecomposition

@[expose] public section

namespace B0109

open Matrix B0059.Statements B0109.Statements

theorem robustness_choiState : robustness (choiState controlledPhase) = 3 := by
  refine le_antisymm robustness_le_three ?_
  unfold robustness
  refine le_csInf ⟨3, three_mem_robustness_set⟩ ?_
  rintro s ⟨hs, σ, hσ, hτ⟩
  exact three_le_of_isSeparable hs hσ hτ

theorem choiRobustness_controlledPhase : choiRobustness controlledPhase = 7 := by
  rw [choiRobustness, robustness_choiState]
  norm_num

theorem product_extent_choi_robustness_gap : ProductExtentChoiRobustnessGap := by
  refine ⟨choiRobustness_controlledPhase,
    fun m c V W h => localDecompositionValue_bound_controlledPhase h,
    loStarCost_bound_controlledPhase, loStarCost_le_productExtent_controlledPhase, ?_⟩
  rw [choiRobustness_controlledPhase]
  exact loStarCost_bound_controlledPhase.trans loStarCost_le_productExtent_controlledPhase

end B0109
