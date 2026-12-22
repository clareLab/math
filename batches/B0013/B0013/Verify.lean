module

public import B0013.Address
public import B0013.Binary
public import B0013.BitProgram
public import B0013.BitsToStack
public import B0013.BitsToTape
public import B0013.Columns
public import B0013.Core
public import B0013.Obstruction
public import B0013.Defs
public import B0013.Failed
public import B0013.Game
public import B0013.Layers
public import B0013.Outer
public import B0013.OuterOrder
public import B0013.OutsideVars
public import B0013.PolyLists
public import B0013.PolyTime
public import B0013.Powers
public import B0013.Irredundant
public import B0013.Radii
public import B0013.Raw
public import B0013.Reader
public import B0013.RegisterBits
public import B0013.RegisterDepth
public import B0013.RegisterCover
public import B0013.RegisterExpansion
public import B0013.RegisterGame
public import B0013.RegisterCheck
public import B0013.RegisterLeaf
public import B0013.RegisterRun
public import B0013.RegisterSpan
public import B0013.RegisterUpper
public import B0013.RegisterWords
public import B0013.Results
public import B0013.StackAtoms
public import B0013.StackBuffers
public import B0013.StackCode
public import B0013.StackLoop
public import B0013.StackParse
public import B0013.StackScan
public import B0013.Statements.Basic
public import B0013.TapeClock
public import B0013.TapeCompose
public import B0013.TapeRate
public import B0013.TapeSweep
public import B0013.TapeUpper
public import B0013.UniformArith
public import B0013.UniformChains
public import B0013.UniformCompiler
public import B0013.UniformControl
public import B0013.UniformData
public import B0013.UniformDigits
public import B0013.UniformLabels
public import B0013.UniformLoop
public import B0013.UniformNames
public import B0013.UniformNested
public import B0013.UniformPolyFrom
public import B0013.WideBits
public import B0013.WideBridge
public import B0013.WideCount
public import B0013.WideEmit
public import B0013.WideGame
public import B0013.WideIndex
public import B0013.WideInstance
public import B0013.WideReduction
public import B0013.WideRows
public import B0013.WideSharp
public import B0013.WideSize
public import B0013.WideTruth

public section

namespace B0013

theorem R0041 : Statements.SharpWidth :=
  sharp_width

#print axioms R0041

theorem R0042 : Statements.WideOr :=
  wide_or

#print axioms R0042

theorem R0043 : Statements.TapeSolver :=
  tape_solver

#print axioms R0043

theorem R0044 : Statements.TapeReduction :=
  tape_reduction

#print axioms R0044

end B0013
