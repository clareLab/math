module

public import B0144.SlicedCertificate

@[expose] public section

namespace B0144

open Statements

theorem pairIndex_six : ∀ i j, i < j → j < 6 → (pairList 6)[pairIndex i j]? = some (i, j) :=
  fun i j hij hj => (by decide +kernel :
    ∀ j < 6, ∀ i < j, (pairList 6)[pairIndex i j]? = some (i, j)) j hj i hij

theorem rotationTable_six : ∀ z < 2 ^ 6, ∀ x : ZMod 6,
    (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
      (rotationTable 6 (Nat.testBit z)).getD x.val 0 ∧
    (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
      (rotationTable 6 (fun i => !Nat.testBit z i)).getD x.val 0 := by
  decide +kernel

def chunksSix : List (List ℕ × List (ℕ × List ℕ)) := [([7, 14, 28], [])]

theorem chunkRange_six : chunkRange 6 15 7 1 6 19 0 chunksSix = true := by
  decide +kernel

theorem cycleCondition_six (A B : ZMod 6 → ZMod 6 → ℝ) (hA : IsAdjacencyMatrix A)
    (hB : IsAdjacencyMatrix B) : CycleCondition (19 / 13) A B := by
  have hcov := forall_of_chunkRange (k := 6) (S := 15) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (forall_lt_zero _) chunksSix chunkRange_six
  have h := cycleCondition_of_chunks pairIndex_six rotationTable_six (q := 13) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (forall_lt_of_eq hcov (by decide))
    A B hA hB
  norm_num at h
  exact h

end B0144
