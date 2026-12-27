module

public import B0144.SlicedCertificate

@[expose] public section

namespace B0144

open Statements

theorem pairIndex_seven : ∀ i j, i < j → j < 7 → (pairList 7)[pairIndex i j]? = some (i, j) :=
  fun i j hij hj => (by decide +kernel :
    ∀ j < 7, ∀ i < j, (pairList 7)[pairIndex i j]? = some (i, j)) j hj i hij

theorem rotationTable_seven : ∀ z < 2 ^ 7, ∀ x : ZMod 7,
    (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
      (rotationTable 7 (Nat.testBit z)).getD x.val 0 ∧
    (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
      (rotationTable 7 (fun i => !Nat.testBit z i)).getD x.val 0 := by
  decide +kernel

theorem chunkRange_seven_0 : chunkRange 7 18 11 1 10 31 0 [([56, 30, 7], [])] = true := by
  decide +kernel

theorem chunkRange_seven_1 : chunkRange 7 18 11 1 10 31 1 [([7, 28, 14], [])] = true := by
  decide +kernel

theorem chunkRange_seven_2 : chunkRange 7 18 11 1 10 31 2 [([30, 15, 60], [])] = true := by
  decide +kernel

theorem chunkRange_seven_3 : chunkRange 7 18 11 1 10 31 3 [([15, 28], [])] = true := by
  decide +kernel

theorem chunkRange_seven_4 : chunkRange 7 18 11 1 10 31 4 [([56, 30, 25], [])] = true := by
  decide +kernel

theorem chunkRange_seven_5 : chunkRange 7 18 11 1 10 31 5 [([30, 28, 14], [])] = true := by
  decide +kernel

theorem chunkRange_seven_6 : chunkRange 7 18 11 1 10 31 6 [([28], [])] = true := by
  decide +kernel

theorem chunkRange_seven_7 : chunkRange 7 18 11 1 10 31 7 [([30], [])] = true := by
  decide +kernel

theorem cycleCondition_seven (A B : ZMod 7 → ZMod 7 → ℝ) (hA : IsAdjacencyMatrix A)
    (hB : IsAdjacencyMatrix B) : CycleCondition (31 / 21) A B := by
  have h0 := forall_lt_zero fun c => ChunkCovered 7 18 c 11 1 10 31
  have h1 := forall_of_chunkRange (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) h0 _ chunkRange_seven_0
  have h2 := forall_of_chunkRange (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) h1 _ chunkRange_seven_1
  have h3 := forall_of_chunkRange (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) h2 _ chunkRange_seven_2
  have h4 := forall_of_chunkRange (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) h3 _ chunkRange_seven_3
  have h5 := forall_of_chunkRange (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) h4 _ chunkRange_seven_4
  have h6 := forall_of_chunkRange (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) h5 _ chunkRange_seven_5
  have h7 := forall_of_chunkRange (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) h6 _ chunkRange_seven_6
  have h8 := forall_of_chunkRange (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) h7 _ chunkRange_seven_7
  have h := cycleCondition_of_chunks pairIndex_seven rotationTable_seven (q := 21) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (forall_lt_of_eq h8 (by decide))
    A B hA hB
  norm_num at h
  exact h

end B0144
