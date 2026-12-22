module

public import B0016.Main
public import B0016.ED.Sound

@[expose] public section

namespace B0016

open B0016.Statements

theorem leavesSound : LeavesSound := by
  intro q A s₀ N₀ G hG hc σ hσ i hi
  have h : LeafReg (paramsOf s₀ N₀ G).len ((paramsOf s₀ N₀ G).edPair q i) := by
    rw [Params.edPair_eq]
    exact leafReg_entShiftS _ _ (leafReg_leafOf q s₀ N₀ G (leaves_lt s₀ N₀ G hG hc i hi))
  exact ⟨edSound A _ σ hσ _ h, edSound A _ σ hσ _ (leafReg_swapS h)⟩

end B0016
