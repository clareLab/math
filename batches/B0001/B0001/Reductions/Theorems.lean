import Mathlib
import B0001.Statements.LevinReduction
import B0001.Reductions.Basic
import B0001.Reductions.Compose
import B0001.Reductions.Host
import B0001.Reductions.LinkerKt

namespace B0001

open B0001.Statements.LevinReduction

theorem levinRedId : LevinRedId :=
  Reductions.levinRedId_of Link.basicSpec

theorem levinRedComp : LevinRedComp :=
  Reductions.levinRedComp_of Link.levinRedCompSpec

theorem levinRedTransport : LevinRedTransport :=
  Reductions.levinRedTransport_of Link.transportSpec

theorem satSolvableIff : SatSolvableIff :=
  Reductions.satSolvableIff

theorem ktTriangle : KtTriangle :=
  Link.la_ktTriangle

end B0001
