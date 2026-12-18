module

public import B0016.Channel
public import B0016.Circuit.Close
public import B0016.Circuit.Expect
public import B0016.Circuit.Logic
public import B0016.Circuit.Ops
public import B0016.Defs.Basic
public import B0016.Defs.Circuit
public import B0016.Defs.Distr
public import B0016.Defs.ED
public import B0016.Defs.Field
public import B0016.Defs.Formula
public import B0016.Defs.Isolate
public import B0016.Defs.Leaf
public import B0016.Defs.Normal
public import B0016.Defs.Pivot
public import B0016.Defs.Polar
public import B0016.Defs.QueryFormula
public import B0016.Defs.Reduction
public import B0016.ED.Circuit
public import B0016.ED.Cond
public import B0016.ED.Flatten
public import B0016.ED.Hash
public import B0016.ED.Run
public import B0016.ED.Sound
public import B0016.Field.Bin
public import B0016.Field.Frame
public import B0016.Field.Irred
public import B0016.Final
public import B0016.Info.Bias
public import B0016.Info.Entropy
public import B0016.Info.Mutual
public import B0016.Isolation.Compile
public import B0016.Isolation.VV
public import B0016.Leaf.Block
public import B0016.Leaf.Identity
public import B0016.Leaf.Shift
public import B0016.Main
public import B0016.Main.Correct
public import B0016.Main.Fraction
public import B0016.Main.Leaves
public import B0016.Main.Params
public import B0016.Main.Unique
public import B0016.Main.Value
public import B0016.Normal
public import B0016.Poly.Ask.AnsGen
public import B0016.Poly.Ask.AnsMain
public import B0016.Poly.Ask.AnsSem
public import B0016.Poly.Ask.AskGen
public import B0016.Poly.Ask.AskHead
public import B0016.Poly.Ask.AskSem
public import B0016.Poly.Ask.Basic
public import B0016.Poly.Ask.FiltSem
public import B0016.Poly.Ask.Kit
public import B0016.Poly.Ask.Loop
public import B0016.Poly.Ask.ReadDepth
public import B0016.Poly.Ask.Split
public import B0016.Poly.Cat
public import B0016.Poly.Closure
public import B0016.Poly.Comp
public import B0016.Poly.EdGen
public import B0016.Poly.Frag
public import B0016.Poly.LeafGen
public import B0016.Poly.NestGen
public import B0016.Poly.Parse
public import B0016.Poly.Pipe
public import B0016.Poly.PlanGen
public import B0016.Poly.PolarGen
public import B0016.Poly.Prep
public import B0016.Poly.QueryFormula.Arith
public import B0016.Poly.QueryFormula.Bits
public import B0016.Poly.QueryFormula.Bound
public import B0016.Poly.QueryFormula.Cells
public import B0016.Poly.QueryFormula.Desc
public import B0016.Poly.QueryFormula.Input
public import B0016.Poly.QueryFormula.Lang
public import B0016.Poly.QueryFormula.Mul
public import B0016.Poly.QueryFormula.Pack
public import B0016.Poly.QueryFormula.Phase
public import B0016.Poly.QueryFormula.Ren
public import B0016.Poly.QueryFormula.Size
public import B0016.Poly.Reduction
public import B0016.Poly.Reg
public import B0016.Poly.RegArith
public import B0016.Poly.RegCompile
public import B0016.Poly.SamGen
public import B0016.Poly.ShiftGen
public import B0016.Poly.TabGen
public import B0016.Poly.Unary
public import B0016.QueryFormula.Address
public import B0016.QueryFormula.Count
public import B0016.QueryFormula.Holds
public import B0016.QueryFormula.Lift
public import B0016.QueryFormula.Linear
public import B0016.QueryFormula.Shape
public import B0016.QueryFormula.Table
public import B0016.SD.Formula
public import B0016.SD.Mix
public import B0016.SD.PolarSize
public import B0016.SD.Polarize
public import B0016.SD.Product
public import B0016.Statements.Basic
public import B0016.Statements.Sampler
public import B0016.Variance

public section

namespace B0016

theorem R0048 : Statements.SqrtAdvantageToSD :=
  B0016.sqrtAdvantageToSD_holds

#print axioms R0048

end B0016
