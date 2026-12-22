import B0001.CookLevin.Chain
import B0001.CookLevin.Cost
import B0001.CookLevin.BoundaryFinal
import B0001.CookLevin.Gen
import B0001.CookLevin.Out
import B0001.CookLevin.PNP
import B0001.CookLevin.Prog
import B0001.CookLevin.Row0
import B0001.CookLevin.SatNP
import B0001.CookLevin.SatTM
import B0001.CookLevin.Step
import B0001.CookLevin.Tableau
import B0001.CookLevin.Theorem
import B0001.CookLevin.Trans
import B0001.Diagonal.BusyBeaver
import B0001.Diagonal.Diag
import B0001.Diagonal.Exp
import B0001.Diagonal.Halting
import B0001.Diagonal.TimeHierarchy
import B0001.Machine.BoundedHalting
import B0001.Machine.BoundedHaltingDecider
import B0001.Machine.StackEq
import B0001.Machine.Compile
import B0001.Machine.Decide
import B0001.Machine.Simulator
import B0001.Machine.Kt
import B0001.Machine.Levin
import B0001.Machine.LevinBasic
import B0001.Machine.LevinPhase
import B0001.Machine.Decoder
import B0001.Machine.Spec
import B0001.Machine.Stacks
import B0001.Machine.Theorems
import B0001.Reductions.Basic
import B0001.Reductions.Compose
import B0001.Reductions.Simulation
import B0001.Reductions.SimulationBasic
import B0001.Reductions.ConcatSpec
import B0001.Reductions.ConcatCore
import B0001.Reductions.ConcatMove
import B0001.Reductions.ConcatKt
import B0001.Reductions.ConcatSeq
import B0001.Reductions.ConcatSize
import B0001.Reductions.Theorems
import B0001.Search.CodeDecider
import B0001.Search.Ctl
import B0001.Search.Equivalence
import B0001.Search.Gives
import B0001.Search.Oracle
import B0001.Search.OracleSpec
import B0001.Search.Pre
import B0001.Search.Sat
import B0001.Search.Spec
import B0001.Search.ToDecision
import B0001.Statements.CNF
import B0001.Statements.Diagonal
import B0001.Statements.Halting
import B0001.Statements.Kt
import B0001.Statements.Levin
import B0001.Statements.LevinReduction
import B0001.Statements.PNP
import B0001.Statements.Search
import B0001.Statements.StackProg
import B0001.TM2.Comp
import B0001.TM2.Block
import B0001.TM2.Proj
import B0001.TM2.RegisterProg
import B0001.TM2.Unary

namespace B0001

theorem R0001 : Statements.Levin.UniversalExists :=
  B0001.universalExists

#print axioms R0001

theorem R0002 : Statements.Levin.UniversalPolyIff :=
  B0001.universalPolyIff

#print axioms R0002

theorem R0003 : Statements.Levin.CompressionIff :=
  B0001.compressionIff

#print axioms R0003

theorem R0004 : Statements.Diagonal.ExpNotSubsetP :=
  B0001.expNotSubsetP

#print axioms R0004

theorem R0005 : Statements.Diagonal.DiagErrsInfinitelyOften :=
  B0001.Diagonal.diagErrsInfinitelyOften

#print axioms R0005

theorem R0006 : Statements.Halting.HaltingUndecidable :=
  B0001.Halting.haltingUndecidable

#print axioms R0006

theorem R0007 : Statements.Halting.BusyBeaverDominates :=
  B0001.Halting.busyBeaverDominates

#print axioms R0007

theorem DiagLangInEXP_holds : Statements.Diagonal.DiagLangInEXP :=
  B0001.Diagonal.diagLangInEXP

#print axioms DiagLangInEXP_holds

theorem DiagLangNotInP_holds : Statements.Diagonal.DiagLangNotInP :=
  B0001.Diagonal.diagLangNotInP

#print axioms DiagLangNotInP_holds

theorem SatVerifyPoly_holds : Statements.Levin.SatVerifyPoly :=
  B0001.satVerifyPoly

#print axioms SatVerifyPoly_holds

theorem UniversalInvariant_holds : Statements.Levin.UniversalInvariant :=
  B0001.universalInvariant

#print axioms UniversalInvariant_holds

theorem SoundPolySearcherIff_holds : Statements.Levin.SoundPolySearcherIff :=
  B0001.soundPolySearcherIff

#print axioms SoundPolySearcherIff_holds

theorem LevinRedId_holds : Statements.LevinReduction.LevinRedId :=
  B0001.levinRedId

#print axioms LevinRedId_holds

theorem LevinRedComp_holds : Statements.LevinReduction.LevinRedComp :=
  B0001.levinRedComp

#print axioms LevinRedComp_holds

theorem LevinRedTransport_holds : Statements.LevinReduction.LevinRedTransport :=
  B0001.levinRedTransport

#print axioms LevinRedTransport_holds

theorem SatSolvableIff_holds : Statements.LevinReduction.SatSolvableIff :=
  B0001.Reductions.satSolvableIff

#print axioms SatSolvableIff_holds

theorem KtTriangle_holds : Statements.LevinReduction.KtTriangle :=
  B0001.ktTriangle

#print axioms KtTriangle_holds

theorem PolyTimeComp_holds : Statements.PNP.PolyTimeComp :=
  B0001.polyTimeComp

#print axioms PolyTimeComp_holds

theorem KarpTrans_holds : Statements.PNP.KarpTrans :=
  B0001.karpTrans

#print axioms KarpTrans_holds

theorem PClosedKarp_holds : Statements.PNP.PClosedKarp :=
  B0001.pClosedKarp

#print axioms PClosedKarp_holds

theorem PSubsetNP_holds : Statements.PNP.PSubsetNP :=
  B0001.pSubsetNP

#print axioms PSubsetNP_holds

theorem SatInNP_holds : Statements.PNP.SatInNP :=
  B0001.satInNP

#print axioms SatInNP_holds

theorem SatNPHard_holds : Statements.PNP.SatNPHard :=
  B0001.satNPHard

#print axioms SatNPHard_holds

theorem CookLevin_holds : Statements.PNP.CookLevin :=
  B0001.cookLevin

#print axioms CookLevin_holds

theorem SatPIffPEqNP_holds : Statements.PNP.SatPIffPEqNP :=
  B0001.satPIffPEqNP

#print axioms SatPIffPEqNP_holds

theorem SearchToDecision_holds : Statements.PNP.SearchToDecision :=
  B0001.searchToDecision

#print axioms SearchToDecision_holds

theorem SearchGivesPEqNP_holds : Statements.PNP.SearchGivesPEqNP :=
  B0001.searchGivesPEqNP

#print axioms SearchGivesPEqNP_holds

theorem SearchIff_holds : Statements.PNP.SearchIff :=
  B0001.searchIff

#print axioms SearchIff_holds

end B0001
