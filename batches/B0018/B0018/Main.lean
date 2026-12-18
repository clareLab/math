module

public import B0018.LogBound
public import B0018.Statements.Main

@[expose] public section

namespace B0018

theorem roughCompositeBound : Statements.RoughCompositeBound :=
  fun _ _ _ room => rough_composite_bound room

theorem halfSieveBound : Statements.HalfSieveBound :=
  half_sieve_bound

theorem chartBound : Statements.ChartBound :=
  fun _ tile _ _ _ dw dh _ live cover => chart_bound tile dw dh live cover

theorem cofactorCollision : Statements.CofactorCollision :=
  fun _ _ _ hn hx hy lt same => cofactor_collision hn hx hy lt same

theorem compositeCount : Statements.CompositeCount :=
  fun _ hn => composite_bound hn

end B0018
