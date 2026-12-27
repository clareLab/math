module

public import B0144.CycleCertificate

@[expose] public section

namespace B0144

open Statements

def rotationChoicesThree : List (ℕ × List ℕ) :=
  [(1, [3]),
   (2, [2]),
   (4, [1])]

def separatedRotationChoicesThree : List (ℕ × List ℕ) :=
  [(1, [3]),
   (2, [2]),
   (4, [1])]

def rotationChoicesFour : List (ℕ × List ℕ) :=
  [(2, [6]),
   (12, [6]),
   (13, [6]),
   (16, [3]),
   (18, [3]),
   (33, [3]),
   (37, [3]),
   (41, [3]),
   (44, [6]),
   (45, [3])]

def separatedRotationChoicesFour : List (ℕ × List ℕ) :=
  [(1, [3]),
   (2, [6]),
   (4, [1]),
   (5, [3]),
   (8, [4]),
   (9, [3]),
   (12, [6]),
   (13, [6]),
   (16, [3]),
   (18, [3, 6]),
   (32, [2]),
   (33, [3]),
   (36, [3]),
   (37, [3]),
   (40, [3]),
   (41, [3]),
   (44, [6]),
   (45, [3])]

def rotationChoicesFive : List (ℕ × List ℕ) :=
  [(2, [6]),
   (8, [12]),
   (9, [3]),
   (12, [14]),
   (13, [14]),
   (16, [3]),
   (17, [3]),
   (18, [14]),
   (34, [2]),
   (40, [12]),
   (44, [6]),
   (45, [3]),
   (66, [14]),
   (80, [12]),
   (81, [3]),
   (82, [14]),
   (128, [3]),
   (130, [7]),
   (132, [1]),
   (136, [12]),
   (140, [6]),
   (160, [3]),
   (162, [7]),
   (164, [3]),
   (168, [12]),
   (170, [12]),
   (172, [12]),
   (173, [12]),
   (174, [12]),
   (256, [6]),
   (257, [7]),
   (260, [6]),
   (261, [3]),
   (264, [6]),
   (265, [3]),
   (268, [6]),
   (269, [6]),
   (272, [3]),
   (273, [3]),
   (281, [3]),
   (285, [6]),
   (301, [3]),
   (320, [3]),
   (321, [7]),
   (325, [3]),
   (333, [6]),
   (336, [3]),
   (337, [3]),
   (338, [14]),
   (339, [3]),
   (341, [3]),
   (345, [3]),
   (349, [3]),
   (396, [6]),
   (397, [6]),
   (428, [12]),
   (429, [3]),
   (514, [6]),
   (528, [3]),
   (530, [7]),
   (546, [6]),
   (578, [6]),
   (592, [12]),
   (593, [3]),
   (594, [14]),
   (595, [7]),
   (610, [5]),
   (626, [14]),
   (640, [7]),
   (642, [7]),
   (658, [7]),
   (672, [3]),
   (674, [7]),
   (676, [3]),
   (678, [7]),
   (682, [3]),
   (684, [3]),
   (686, [6]),
   (690, [7]),
   (722, [6]),
   (738, [6]),
   (754, [7]),
   (849, [3]),
   (850, [14]),
   (851, [7])]

theorem pairIndex_one : ∀ i j, i < j → j < 1 → (pairList 1)[pairIndex i j]? = some (i, j) :=
  fun i j hij hj => (by decide +kernel :
    ∀ j < 1, ∀ i < j, (pairList 1)[pairIndex i j]? = some (i, j)) j hj i hij

theorem rotationTable_one : ∀ z < 2 ^ 1, ∀ x : ZMod 1,
    (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
      (rotationTable 1 (Nat.testBit z)).getD x.val 0 ∧
    (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
      (rotationTable 1 (fun i => !Nat.testBit z i)).getD x.val 0 := by
  decide +kernel

theorem pairIndex_two : ∀ i j, i < j → j < 2 → (pairList 2)[pairIndex i j]? = some (i, j) :=
  fun i j hij hj => (by decide +kernel :
    ∀ j < 2, ∀ i < j, (pairList 2)[pairIndex i j]? = some (i, j)) j hj i hij

theorem rotationTable_two : ∀ z < 2 ^ 2, ∀ x : ZMod 2,
    (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
      (rotationTable 2 (Nat.testBit z)).getD x.val 0 ∧
    (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
      (rotationTable 2 (fun i => !Nat.testBit z i)).getD x.val 0 := by
  decide +kernel

theorem pairIndex_three : ∀ i j, i < j → j < 3 → (pairList 3)[pairIndex i j]? = some (i, j) :=
  fun i j hij hj => (by decide +kernel :
    ∀ j < 3, ∀ i < j, (pairList 3)[pairIndex i j]? = some (i, j)) j hj i hij

theorem rotationTable_three : ∀ z < 2 ^ 3, ∀ x : ZMod 3,
    (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
      (rotationTable 3 (Nat.testBit z)).getD x.val 0 ∧
    (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
      (rotationTable 3 (fun i => !Nat.testBit z i)).getD x.val 0 := by
  decide +kernel

theorem pairIndex_four : ∀ i j, i < j → j < 4 → (pairList 4)[pairIndex i j]? = some (i, j) :=
  fun i j hij hj => (by decide +kernel :
    ∀ j < 4, ∀ i < j, (pairList 4)[pairIndex i j]? = some (i, j)) j hj i hij

theorem rotationTable_four : ∀ z < 2 ^ 4, ∀ x : ZMod 4,
    (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
      (rotationTable 4 (Nat.testBit z)).getD x.val 0 ∧
    (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
      (rotationTable 4 (fun i => !Nat.testBit z i)).getD x.val 0 := by
  decide +kernel

theorem pairIndex_five : ∀ i j, i < j → j < 5 → (pairList 5)[pairIndex i j]? = some (i, j) :=
  fun i j hij hj => (by decide +kernel :
    ∀ j < 5, ∀ i < j, (pairList 5)[pairIndex i j]? = some (i, j)) j hj i hij

theorem rotationTable_five : ∀ z < 2 ^ 5, ∀ x : ZMod 5,
    (runRotation (Equiv.addRight 1) (fun y => z.testBit y.val) x).val =
      (rotationTable 5 (Nat.testBit z)).getD x.val 0 ∧
    (runRotation (Equiv.addRight 1) (fun y => !z.testBit y.val) x).val =
      (rotationTable 5 (fun i => !Nat.testBit z i)).getD x.val 0 := by
  decide +kernel

theorem conditionCheck_one : conditionCheck 1 1 1 [] = true := by
  decide +kernel

theorem cycleCondition_one (A B : ZMod 1 → ZMod 1 → ℝ) (hA : IsAdjacencyMatrix A)
    (hB : IsAdjacencyMatrix B) : CycleCondition 1 A B := by
  have h := cycleCondition_of_conditionCheck pairIndex_one rotationTable_one 1 1 [] (by norm_num)
    conditionCheck_one A B hA hB
  norm_num at h
  exact h

theorem conditionCheck_two : conditionCheck 2 1 1 [] = true := by
  decide +kernel

theorem cycleCondition_two (A B : ZMod 2 → ZMod 2 → ℝ) (hA : IsAdjacencyMatrix A)
    (hB : IsAdjacencyMatrix B) : CycleCondition 1 A B := by
  have h := cycleCondition_of_conditionCheck pairIndex_two rotationTable_two 1 1 [] (by norm_num)
    conditionCheck_two A B hA hB
  norm_num at h
  exact h

theorem conditionCheck_three : conditionCheck 3 5 4 rotationChoicesThree = true := by
  decide +kernel

theorem cycleCondition_three (A B : ZMod 3 → ZMod 3 → ℝ) (hA : IsAdjacencyMatrix A)
    (hB : IsAdjacencyMatrix B) : CycleCondition (5 / 4) A B := by
  have h := cycleCondition_of_conditionCheck pairIndex_three rotationTable_three 5 4
    rotationChoicesThree (by norm_num) conditionCheck_three A B hA hB
  norm_num at h
  exact h

theorem conditionCheck_four : conditionCheck 4 4 3 rotationChoicesFour = true := by
  decide +kernel

theorem cycleCondition_four (A B : ZMod 4 → ZMod 4 → ℝ) (hA : IsAdjacencyMatrix A)
    (hB : IsAdjacencyMatrix B) : CycleCondition (4 / 3) A B := by
  have h := cycleCondition_of_conditionCheck pairIndex_four rotationTable_four 4 3
    rotationChoicesFour (by norm_num) conditionCheck_four A B hA hB
  norm_num at h
  exact h

theorem conditionCheck_five : conditionCheck 5 7 5 rotationChoicesFive = true := by
  decide +kernel

theorem cycleCondition_five (A B : ZMod 5 → ZMod 5 → ℝ) (hA : IsAdjacencyMatrix A)
    (hB : IsAdjacencyMatrix B) : CycleCondition (7 / 5) A B := by
  have h := cycleCondition_of_conditionCheck pairIndex_five rotationTable_five 7 5
    rotationChoicesFive (by norm_num) conditionCheck_five A B hA hB
  norm_num at h
  exact h

theorem separatedCheck_three : separatedCheck 3 6 5 separatedRotationChoicesThree = true := by
  decide +kernel

theorem separatedCycleCondition_three (A B : ZMod 3 → ZMod 3 → ℝ) (hA : IsAdjacencyMatrix A)
    (hB : IsAdjacencyMatrix B) : SeparatedCycleCondition (6 / 5) A B := by
  have h := separatedCycleCondition_of_separatedCheck pairIndex_three rotationTable_three
    6 5 separatedRotationChoicesThree (by norm_num) separatedCheck_three A B hA hB
  norm_num at h
  exact h

theorem separatedCheck_four : separatedCheck 4 5 4 separatedRotationChoicesFour = true := by
  decide +kernel

theorem separatedCycleCondition_four (A B : ZMod 4 → ZMod 4 → ℝ) (hA : IsAdjacencyMatrix A)
    (hB : IsAdjacencyMatrix B) : SeparatedCycleCondition (5 / 4) A B := by
  have h := separatedCycleCondition_of_separatedCheck pairIndex_four rotationTable_four
    5 4 separatedRotationChoicesFour (by norm_num) separatedCheck_four A B hA hB
  norm_num at h
  exact h

end B0144
