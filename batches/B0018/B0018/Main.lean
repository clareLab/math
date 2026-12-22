module

public import B0018.LogBound
public import B0018.Statements.Main

@[expose] public section

namespace B0018

theorem roughCompositeBound : Statements.RoughCompositeBound :=
  fun _ _ _ hsize => rough_composite_bound hsize

theorem halfSieveBound : Statements.HalfSieveBound :=
  rough_composite_log_bound

theorem chartBound : Statements.ChartBound :=
  fun _ hf _ _ _ dw dh _ hS cover => residueInjective_sieve_bound hf dw dh hS cover

theorem cofactorCollision : Statements.CofactorCollision :=
  fun _ _ _ hn hx hy lt same => cofactor_collision hn hx hy lt same

theorem compositeCount : Statements.CompositeCount :=
  fun _ hn => composite_bound hn

end B0018
