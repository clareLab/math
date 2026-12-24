module

public import B0102.CayleySumGraphs.Instances

public section

namespace B0102.Certificates.N08

open B0102.BranchAndBound B0102.CayleySumGraphs

def part0001Chunk1 : List ℕ := [
  0x10101000101010085,
  0x101000001,
  0x300010001010099,
  0x10001010001,
  0x2000100000000,
  0x100010001,
  0x2000100000000,
  0x100010001,
  0x4000002020115,
  0x202020002,
  0x40002020100,
  0x3020003,
  0x20003020303019d,
  0x30301010003,
  0x20102030119,
  0x202010100,
  0x30200010100,
  0x5000302,
  0x100030203030100,
  0x20203000203,
  0x100030203030180,
  0x304000304,
  0x100030203030180,
  0x4030304,
  0x1040304040200,
  0x104030404,
  0x3060506060300,
  0x101030607]

def part0001 : List ℕ :=
  List.flatten [part0001Chunk1]

theorem check_part0001 :
    checkParts cayleySumGraph8 [[(0, 0)]]
      part0001 [] [] = true := by
  decide +kernel

end B0102.Certificates.N08
