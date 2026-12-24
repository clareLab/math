module

public import B0102.CayleySumGraphs.Instances

public section

namespace B0102.Certificates.N20

open B0102.BranchAndBound B0102.CayleySumGraphs

def part0008Chunk1 : List ℕ := [
  0x10101010101010000000101010101010100000085,
  0x1010101000000000000010101,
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

def part0008 : List ℕ :=
  List.flatten [part0008Chunk1]

theorem check_part0008 :
    checkParts cayleySumGraph20 [[(0, 1)]]
      part0008 []
      ([[(1, 0), (0, 1)]] ++
        [[(1, 2), (0, 1)]] ++
        [[(1, 3), (0, 1)], [(1, 4), (0, 1)], [(1, 5), (0, 1)], [(1, 6), (0, 1)], [(1, 7), (0, 1)],
          [(1, 8), (0, 1)], [(1, 9), (0, 1)], [(1, 10), (0, 1)], [(1, 11), (0, 1)],
          [(1, 12), (0, 1)], [(1, 13), (0, 1)], [(1, 14), (0, 1)], [(1, 15), (0, 1)],
          [(1, 16), (0, 1)], [(1, 17), (0, 1)], [(1, 18), (0, 1)],
          [(1, 19), (0, 1)]]) = true := by
  decide +kernel

end B0102.Certificates.N20
