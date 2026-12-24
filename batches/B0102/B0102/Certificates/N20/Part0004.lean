module

public import B0102.CayleySumGraphs.Instances

public section

namespace B0102.Certificates.N20

open B0102.BranchAndBound B0102.CayleySumGraphs

def part0004Chunk1 : List ℕ := [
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

def part0004 : List ℕ :=
  List.flatten [part0004Chunk1]

theorem check_part0004 :
    checkParts cayleySumGraph20 [[(0, 0)]]
      part0004 []
      ([[(1, 1), (0, 0)]] ++
        [[(1, 2), (0, 0)], [(1, 3), (0, 0)], [(1, 4), (0, 0)], [(1, 5), (0, 0)], [(1, 6), (0, 0)],
          [(1, 7), (0, 0)], [(1, 8), (0, 0)], [(1, 9), (0, 0)]] ++
        [[(1, 10), (0, 0)], [(1, 11), (0, 0)], [(1, 12), (0, 0)], [(1, 13), (0, 0)],
          [(1, 14), (0, 0)], [(1, 15), (0, 0)], [(1, 16), (0, 0)], [(1, 17), (0, 0)],
          [(1, 18), (0, 0)], [(1, 19), (0, 0)]]) = true := by
  decide +kernel

end B0102.Certificates.N20
