module

public import B0144.CycleCertificateEight0
public import B0144.CycleCertificateEight1
public import B0144.CycleCertificateEight2
public import B0144.CycleCertificateEight3
public import B0144.CycleCertificateEight4
public import B0144.CycleCertificateEight5
public import B0144.CycleCertificateEight6
public import B0144.CycleCertificateEight7
public import B0144.CycleCertificateEight8
public import B0144.CycleCertificateEight9
public import B0144.CycleCertificateEight10
public import B0144.CycleCertificateEight11
public import B0144.CycleCertificateEight12
public import B0144.CycleCertificateEight13
public import B0144.CycleCertificateEight14
public import B0144.CycleCertificateEight15
public import B0144.CycleCertificateEight16
public import B0144.CycleCertificateEight17
public import B0144.CycleCertificateEight18
public import B0144.CycleCertificateEight19
public import B0144.CycleCertificateEight20
public import B0144.CycleCertificateEight21
public import B0144.CycleCertificateEight22
public import B0144.CycleCertificateEight23
public import B0144.CycleCertificateEight24
public import B0144.CycleCertificateEight25
public import B0144.CycleCertificateEight26
public import B0144.CycleCertificateEight27
public import B0144.CycleCertificateEight28
public import B0144.CycleCertificateEight29
public import B0144.CycleCertificateEight30
public import B0144.CycleCertificateEight31

@[expose] public section

namespace B0144

open Statements

theorem pairIndex_eight : ∀ i j, i < j → j < 8 → (pairList 8)[pairIndex i j]? = some (i, j) :=
  fun i j hij hj => (by decide +kernel :
    ∀ j < 8, ∀ i < j, (pairList 8)[pairIndex i j]? = some (i, j)) j hj i hij

theorem rotationTable_eight : ∀ z < 2 ^ 8, ∀ x : ZMod 8,
    (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
      (rotationTable 8 (Nat.testBit z)).getD x.val 0 ∧
    (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
      (rotationTable 8 (fun i => !Nat.testBit z i)).getD x.val 0 := by
  decide +kernel

theorem chunkCovered_eight :
    ∀ c < 2 ^ ((pairList 8).length - 16), ChunkCovered 8 16 c 1 0 1 3 := by
  have h := chunkCovered_eight_range0
  replace h := forall_range_append h chunkCovered_eight_range1
  replace h := forall_range_append h chunkCovered_eight_range2
  replace h := forall_range_append h chunkCovered_eight_range3
  replace h := forall_range_append h chunkCovered_eight_range4
  replace h := forall_range_append h chunkCovered_eight_range5
  replace h := forall_range_append h chunkCovered_eight_range6
  replace h := forall_range_append h chunkCovered_eight_range7
  replace h := forall_range_append h chunkCovered_eight_range8
  replace h := forall_range_append h chunkCovered_eight_range9
  replace h := forall_range_append h chunkCovered_eight_range10
  replace h := forall_range_append h chunkCovered_eight_range11
  replace h := forall_range_append h chunkCovered_eight_range12
  replace h := forall_range_append h chunkCovered_eight_range13
  replace h := forall_range_append h chunkCovered_eight_range14
  replace h := forall_range_append h chunkCovered_eight_range15
  replace h := forall_range_append h chunkCovered_eight_range16
  replace h := forall_range_append h chunkCovered_eight_range17
  replace h := forall_range_append h chunkCovered_eight_range18
  replace h := forall_range_append h chunkCovered_eight_range19
  replace h := forall_range_append h chunkCovered_eight_range20
  replace h := forall_range_append h chunkCovered_eight_range21
  replace h := forall_range_append h chunkCovered_eight_range22
  replace h := forall_range_append h chunkCovered_eight_range23
  replace h := forall_range_append h chunkCovered_eight_range24
  replace h := forall_range_append h chunkCovered_eight_range25
  replace h := forall_range_append h chunkCovered_eight_range26
  replace h := forall_range_append h chunkCovered_eight_range27
  replace h := forall_range_append h chunkCovered_eight_range28
  replace h := forall_range_append h chunkCovered_eight_range29
  replace h := forall_range_append h chunkCovered_eight_range30
  replace h := forall_range_append h chunkCovered_eight_range31
  intro c hc
  exact h c (Nat.zero_le c) (lt_of_lt_of_eq hc (by decide))

theorem cycleCondition_eight (A B : ZMod 8 → ZMod 8 → ℝ) (hA : IsAdjacencyMatrix A)
    (hB : IsAdjacencyMatrix B) : CycleCondition (3 / 2) A B := by
  have h := cycleCondition_of_chunks pairIndex_eight rotationTable_eight (q := 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chunkCovered_eight A B hA hB
  norm_num at h
  exact h

end B0144
