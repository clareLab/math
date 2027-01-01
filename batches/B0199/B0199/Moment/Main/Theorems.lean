module

public import B0199.Moment.Main.BasicSpecs
public import B0199.Moment.Main.LevelSign
public import B0199.Moment.Conditions
public import B0199.Moment.MomentConditions
public import B0199.Moment.Main.FibreRectangles
public import B0199.Moment.Main.CellRectangleBound

public section

namespace B0199.Moment.Main

open B0199.Moment

theorem levelColumnsOfTame : LevelColumnsOfTame :=
  fun _ => B0199.Moment.levelColumnsP

theorem tameGeneratorsExist : Local.TameGeneratorsExist :=
  B0199.Moment.tameGeneratorsExist

theorem formScaleSpec : FormScaleSpec := fun D _ hT =>
  formScale_spec D ((lowLattices_spec D).1 _ hT)

theorem levelSignSpec : LevelSignSpec := fun D _ hT =>
  levelSign_spec D ((lowLattices_spec D).1 _ hT)

theorem lowColumnsSpec : LowColumnsSpec := fun D _ hT v =>
  lowColumns_spec ((lowLattices_spec D).1 _ hT) v

theorem firstMomentConditional : FirstMomentConditional :=
  firstMomentConditional_of_fibre fibreRectangleConditional cellRectangleOfFibre

end B0199.Moment.Main
