module

public import B0032.Explicit
public import B0032.Small
public import B0032.Four
public import B0032.Five.Main
public import B0032.Statements.Main

@[expose] public section

namespace B0032
open B0032.Statements

theorem explicit_threshold : ExplicitThreshold :=
  ⟨explicit_sat, sat_one_one, not_sat_one_zero,
    fun _ odd three => ⟨sat_odd odd, not_sat_odd_two odd three⟩,
    fun _ pos even => not_sat_even_three pos even, Five.sat_two_five, Four.not_sat_two_four⟩

end B0032
