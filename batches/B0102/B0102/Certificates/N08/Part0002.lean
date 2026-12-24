module

public import B0102.CayleySumGraphs.Instances

public section

namespace B0102.Certificates.N08

open B0102.BranchAndBound B0102.CayleySumGraphs

def part0002Chunk1 : List ℕ := [
  0x303020303000185,
  0x3030101000104,
  0x100010001010080,
  0x30301010002,
  0x100030203030100,
  0x20003020003,
  0x100030203030100,
  0x20000020303]

def part0002 : List ℕ :=
  List.flatten [part0002Chunk1]

theorem check_part0002 :
    checkParts cayleySumGraph8 [[(0, 2)]]
      part0002 [] [] = true := by
  decide +kernel

end B0102.Certificates.N08
