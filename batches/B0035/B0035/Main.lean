module

public import B0035.Blowup
public import B0035.Gap
public import B0035.Statements.Main

@[expose] public section

namespace B0035
open Statements

theorem three_halves_gap : ThreeHalvesGap :=
  ⟨exists_three_halves_gap, fun _ _ _ m hm hn ha => family_bounds m hm hn ha⟩

theorem blowup_parity : BlowupParity := fun n a _ _ h4 he ho h3 h2 hb =>
  blowup_bounds (n := n) (a := a) ⟨h4, he, ho, h3, h2⟩ hb

end B0035
