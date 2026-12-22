module

public import B0017.PlaneModel

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

def bitsOf (m : Fin 128) (i : Label) := m.val.testBit i.val

def fullColumns : Label → Triple (ZMod 2) :=
  ![(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1)]

theorem full_model : Model (bitsOf 127) fullColumns := by decide +kernel

end
end B0017.Z4Cube
