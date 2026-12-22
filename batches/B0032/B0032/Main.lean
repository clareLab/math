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
  ⟨explicit_works, works_one_one, not_works_one_zero,
    fun _ odd three => ⟨works_odd odd, not_works_odd_two odd three⟩,
    fun _ pos even => not_works_even_three pos even, Five.works_two_five, Four.not_works_two_four⟩

end B0032
