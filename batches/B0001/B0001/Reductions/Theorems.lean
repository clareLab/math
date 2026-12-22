import Mathlib
import B0001.Statements.LevinReduction
import B0001.Reductions.Basic
import B0001.Reductions.Compose
import B0001.Reductions.Simulation
import B0001.Reductions.ConcatKt

namespace B0001

open B0001.Statements.LevinReduction

theorem levinRedId : LevinRedId :=
  Reductions.levinRedId_of Concat.basicSpec

theorem levinRedComp : LevinRedComp :=
  Reductions.levinRedComp_of Concat.levinRedCompSpec

theorem levinRedTransport : LevinRedTransport :=
  Reductions.levinRedTransport_of Concat.transportSpec

theorem ktTriangle : KtTriangle :=
  Concat.la_ktTriangle

end B0001
