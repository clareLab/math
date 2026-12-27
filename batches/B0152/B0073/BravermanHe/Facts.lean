module

public import B0073.BravermanHe.Check

@[expose] public section

namespace B0073.BravermanHe

theorem incidences_eq : incidences = incidenceTable := by
  decide +kernel

def endpointsOf (t : List (ℕ × ℕ)) (q : ℕ) : Fin 182 × Fin 182 :=
  let p := t.getD q (0, 0)
  if topologicalOrder.idxOf p.1 < topologicalOrder.idxOf p.2 then (vertex p.1, vertex p.2)
  else (vertex p.2, vertex p.1)

theorem endpoints_eq (q : ℕ) : endpoints q = endpointsOf incidenceTable q := by
  rw [endpoints, incidences_eq]
  rfl

def senderOf (q : ℕ) : ℕ :=
  if q ∈ deleted then (endpointsOf incidenceTable q).2.val
  else (endpointsOf incidenceTable q).1.val

def isInputAt (v i : ℕ) : Bool :=
  if i < 910 then !(deleted.contains i) && (endpointsOf incidenceTable i).2.val == v
  else sessionList.contains (i - 910) &&
    (endpointsOf incidenceTable (i - 910)).1.val == v

def causalityCheck (q : ℕ) : Bool :=
  decide (topologicalOrder.idxOf (endpointsOf incidenceTable q).1.val <
    topologicalOrder.idxOf (endpointsOf incidenceTable q).2.val) &&
  (certificate.getD q []).all fun ic => isInputAt (senderOf q) ic.1

theorem causalityCheck_block0 : (List.range' 0 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block1 : (List.range' 70 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block2 : (List.range' 140 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block3 : (List.range' 210 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block4 : (List.range' 280 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block5 : (List.range' 350 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block6 : (List.range' 420 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block7 : (List.range' 490 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block8 : (List.range' 560 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block9 : (List.range' 630 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block10 : (List.range' 700 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block11 : (List.range' 770 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_block12 : (List.range' 840 70).all causalityCheck = true := by
  decide +kernel

theorem causalityCheck_all (q : ℕ) (hq : q < 910) : causalityCheck q = true := by
  have hall : ∀ k < 13, (List.range' (70 * k) 70).all causalityCheck = true := by
    intro k hk
    interval_cases k
    exacts [causalityCheck_block0, causalityCheck_block1, causalityCheck_block2,
      causalityCheck_block3, causalityCheck_block4, causalityCheck_block5, causalityCheck_block6,
      causalityCheck_block7, causalityCheck_block8, causalityCheck_block9, causalityCheck_block10,
      causalityCheck_block11, causalityCheck_block12]
  have h := hall (q / 70) (by omega)
  rw [List.all_eq_true] at h
  exact h q (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem endpoints_order (q : ℕ) (hq : q < 910) :
    topologicalOrder.idxOf (endpoints q).1.val < topologicalOrder.idxOf (endpoints q).2.val := by
  have h := causalityCheck_all q hq
  simp only [causalityCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [endpoints_eq]
  exact h.1

theorem sessionList_spec :
    ∀ q < 910, (q ∈ deleted ∧ q ∉ nonSessions) ↔ q ∈ sessionList := by
  decide +kernel

theorem sessionList_lt : ∀ q ∈ sessionList, q < 910 := by
  decide +kernel

theorem sessionList_length : sessionList.length = 157 := by
  decide +kernel

end B0073.BravermanHe
