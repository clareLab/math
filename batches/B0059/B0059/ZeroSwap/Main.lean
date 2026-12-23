module

public import B0059.ZeroSwap.Lower
public import B0059.ZeroSwap.Protocol

@[expose] public section

namespace B0059

open Statements

theorem zero_swap_costs : ZeroSwapCosts := by
  intro d k hd _
  have : NeZero d := ⟨by omega⟩
  exact ⟨fun m c G hG hdec => zeroSwap_lower d k m c G hG hdec, zeroSwap_upper k⟩

end B0059
