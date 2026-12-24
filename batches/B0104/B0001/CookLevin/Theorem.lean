module

public import Mathlib
public import B0001.CookLevin.PNP
public import B0001.CookLevin.Row0
public import B0001.CookLevin.BoundaryFinal
public import B0001.CookLevin.Trans
public import B0001.CookLevin.Cost
public import B0001.CookLevin.Chain

@[expose] public section

namespace B0001

open B0001.Statements.PNP

theorem satNPHard : SatNPHard :=
  CL.satNPHard_of
    (fun M q x => CL.genP_out M q (CL.out_initX M) (CL.out_initW M) (CL.out_initR M)
      (CL.out_initO M) (CL.out_boundaryP M) (CL.out_transP M) (CL.out_finalP M) x)
    (fun M q => CL.genP_cost M q (CL.pb_initW M) (CL.pb_initR M) (CL.pb_initO M)
      (CL.pb_boundaryP M) (CL.pb_transP M) (CL.pb_finalP M))

theorem cookLevin : CookLevin := ⟨satInNP, satNPHard⟩

theorem satPIffPEqNP : SatPIffPEqNP := satPIffPEqNP_of_cookLevin cookLevin

end B0001
