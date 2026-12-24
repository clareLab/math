module

public import B0102.CayleySumGraphs.Instances

public section

namespace B0102.Certificates.N20

open B0102.BranchAndBound B0102.CayleySumGraphs

def part0011Chunk1 : List ℕ := [
  0x10404040404040303030404040401010100000205,
  0x3030303000001010101000000000001040404,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0,
  3,
  0]

def part0011 : List ℕ :=
  List.flatten [part0011Chunk1]

theorem check_part0011 :
    checkParts cayleySumGraph20 [[(0, 4)]]
      part0011 []
      ([[(1, 0), (0, 4)], [(1, 1), (0, 4)], [(1, 2), (0, 4)]] ++
        [[(1, 3), (0, 4)], [(1, 5), (0, 4)], [(1, 6), (0, 4)], [(1, 7), (0, 4)], [(1, 8), (0, 4)],
          [(1, 9), (0, 4)], [(1, 10), (0, 4)], [(1, 11), (0, 4)], [(1, 12), (0, 4)],
          [(1, 13), (0, 4)], [(1, 14), (0, 4)], [(1, 15), (0, 4)], [(1, 16), (0, 4)],
          [(1, 17), (0, 4)], [(1, 18), (0, 4)], [(1, 19), (0, 4)]]) = true := by
  decide +kernel

end B0102.Certificates.N20
