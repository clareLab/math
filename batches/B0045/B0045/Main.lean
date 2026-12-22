module

public import B0045.Cyclic
public import B0045.Defect

@[expose] public section

namespace B0045

open Statements

theorem abelian_family_violation : AbelianFamilyViolation := by
  refine ⟨fun M I _ _ _ _ k hc a l hal => finsetRankDefect_eq hc hal, ?_⟩
  intro I _ _ k hk hc a l hal
  have : NeZero (k ^ 2) := ⟨by positivity⟩
  refine ⟨by rw [finsetRankDefect_eq hc hal, card_nsmulRange_inf], ?_⟩
  exact Real.logb_pos (by norm_num) (by exact_mod_cast hk)

end B0045
