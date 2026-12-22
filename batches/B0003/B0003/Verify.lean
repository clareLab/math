import B0003.Decoder.Checks
import B0003.Decoder.Fourier
import B0003.Decoder.Main
import B0003.Decoder.Prog
import B0003.Decoder.Round
import B0003.Gadget.Gates
import B0003.Gadget.Lift
import B0003.Gadget.Main
import B0003.Gadget.Shape
import B0003.Gadget.Side
import B0003.HalfRadius
import B0003.Isolation.Compile
import B0003.Isolation.Field
import B0003.Isolation.Main
import B0003.Isolation.Run
import B0003.Padding.Clip
import B0003.Padding.Main
import B0003.Parity
import B0003.Statements.Basic
import B0003.Statements.Decoder
import B0003.Statements.Gadget
import B0003.Statements.Isolation
import B0003.Statements.Padding

namespace B0003

theorem R0009 : Statements.HalfRadiusDecoder :=
  B0003.halfRadiusDecoder

#print axioms R0009

theorem R0010 : Statements.FewSolutionDecoder :=
  B0003.fewSolutionDecoder

#print axioms R0010

theorem R0011 : Statements.PaddedDecoder :=
  B0003.paddedDecoderThm

#print axioms R0011

theorem ListBound_holds : Statements.ListBound :=
  B0003.listBound

#print axioms ListBound_holds

theorem TrueTagSurvives_holds : Statements.TrueTagSurvives :=
  B0003.trueTagSurvives

#print axioms TrueTagSurvives_holds

theorem HalfRadiusAdmissible_holds : Statements.HalfRadiusAdmissible :=
  B0003.halfRadiusAdmissible

#print axioms HalfRadiusAdmissible_holds

theorem CrossGadget_holds : Statements.CrossGadget :=
  B0003.crossGadget

#print axioms CrossGadget_holds

theorem CompiledTests_holds : Statements.CompiledTests :=
  B0003.compiledTests

#print axioms CompiledTests_holds

theorem IsolationDecoder_holds : Statements.IsolationDecoder :=
  B0003.isolationDecoder

#print axioms IsolationDecoder_holds

theorem FieldIsolation_holds : Statements.FieldIsolation :=
  B0003.fieldIsolation

#print axioms FieldIsolation_holds

theorem BinaryField_holds : Statements.BinaryField :=
  B0003.binaryField

#print axioms BinaryField_holds

theorem PaddedGadget_holds : Statements.PaddedGadget :=
  B0003.paddedGadget

#print axioms PaddedGadget_holds

theorem ClipSurplus_holds : Statements.ClipSurplus :=
  B0003.clipSurplus

#print axioms ClipSurplus_holds

end B0003
