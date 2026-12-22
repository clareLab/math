import B0004.Address
import B0004.AddressFibers
import B0004.AddressSize
import B0004.AddressTwoTrue
import B0004.Base
import B0004.Bounds
import B0004.Compiler
import B0004.Count
import B0004.Cycles
import B0004.Decode
import B0004.Encoding
import B0004.Fiber
import B0004.Gadget
import B0004.Instances
import B0004.Local
import B0004.Moments
import B0004.Search
import B0004.Size
import B0004.Solutions
import B0004.Statements.Algorithm
import B0004.Statements.Basic
import B0004.Statements.Construction
import B0004.Statements.Main
import B0004.Statements.Vector
import B0004.Structure
import B0004.Theorems
import B0004.TwoTrue
import B0004.VectorFinal
import B0004.VectorLogic
import B0004.VectorMain

namespace B0004

theorem R0012 : Statements.SmallBiasHardness :=
  B0004.smallBiasHardness

#print axioms R0012

theorem R0013 : Statements.CliqueToLogBias :=
  B0004.cliqueToLogBias

#print axioms R0013

theorem R0014 : Statements.CliqueToSlowBias :=
  B0004.cliqueToSlowBias

#print axioms R0014

theorem R0015 : Statements.SmallBiasSearch :=
  B0004.smallBiasSearch

#print axioms R0015

theorem R0016 : Statements.VectorToSparse :=
  B0004.vectorToSparse

#print axioms R0016

theorem CompilerCSP_holds : Statements.CompilerCSP :=
  B0004.compilerCSP

#print axioms CompilerCSP_holds

theorem CompilerExceptions_holds : Statements.CompilerExceptions :=
  B0004.compilerExceptions

#print axioms CompilerExceptions_holds

end B0004
