import Mathlib
import B0001.Statements.Halting
import B0001.Diagonal.Halting
import B0001.Diagonal.BusyBeaver

namespace B0001

theorem haltingUndecidable : B0001.Statements.Halting.HaltingUndecidable :=
  Halting.haltingUndecidable

theorem busyBeaverDominates : B0001.Statements.Halting.BusyBeaverDominates :=
  Halting.busyBeaverDominates

end B0001
