module

public import B0073.BravermanHe.Facts
public import B0152.BravermanHe.Certificate

@[expose] public section

namespace B0152.BravermanHe

open B0073 B0073.BravermanHe

def walkCheck : ℕ → List ℕ → ℕ → Bool
  | u, [], t => u == t
  | u, q :: l, t =>
    (decide (q < 910) && !deleted.contains q) &&
      if (endpointsOf incidenceTable q).1.val == u then
        walkCheck (endpointsOf incidenceTable q).2.val l t
      else
        (endpointsOf incidenceTable q).2.val == u &&
          walkCheck (endpointsOf incidenceTable q).1.val l t

def entryCheck (x : WeightedPath) : Bool :=
  sessionList.contains x.session &&
    walkCheck (endpointsOf incidenceTable x.session).1.val x.edges
      (endpointsOf incidenceTable x.session).2.val

def edgeSum (q : ℕ) : ℕ :=
  (pathTable.map fun x => x.weight * x.edges.countP fun r => r == q).sum

def sessionSum (q : ℕ) : ℕ :=
  (pathTable.map fun x => if x.session = q then x.weight else 0).sum

def edgeCheck (q : ℕ) : Bool :=
  deleted.contains q || edgeSum q == 157 * denominator

def sessionCheck (q : ℕ) : Bool :=
  sessionSum q == 147 * denominator

theorem entryCheck_block0 : pathTable0.all entryCheck = true := by
  decide +kernel

theorem entryCheck_block1 : pathTable1.all entryCheck = true := by
  decide +kernel

theorem entryCheck_block2 : pathTable2.all entryCheck = true := by
  decide +kernel

theorem entryCheck_block3 : pathTable3.all entryCheck = true := by
  decide +kernel

theorem entryCheck_block4 : pathTable4.all entryCheck = true := by
  decide +kernel

theorem entryCheck_block5 : pathTable5.all entryCheck = true := by
  decide +kernel

theorem entryCheck_block6 : pathTable6.all entryCheck = true := by
  decide +kernel

theorem entryCheck_block7 : pathTable7.all entryCheck = true := by
  decide +kernel

theorem entryCheck_block8 : pathTable8.all entryCheck = true := by
  decide +kernel

theorem entryCheck_block9 : pathTable9.all entryCheck = true := by
  decide +kernel

theorem entryCheck_block10 : pathTable10.all entryCheck = true := by
  decide +kernel

theorem entryCheck_all : ∀ x ∈ pathTable, entryCheck x = true := by
  have h := List.all_eq_true.1 (by
    simp only [pathTable, List.all_append, entryCheck_block0, entryCheck_block1,
      entryCheck_block2, entryCheck_block3, entryCheck_block4, entryCheck_block5,
      entryCheck_block6, entryCheck_block7, entryCheck_block8, entryCheck_block9,
      entryCheck_block10, Bool.and_self] : pathTable.all entryCheck = true)
  exact h

theorem edgeCheck_block0 : (List.range' 0 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block1 : (List.range' 70 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block2 : (List.range' 140 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block3 : (List.range' 210 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block4 : (List.range' 280 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block5 : (List.range' 350 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block6 : (List.range' 420 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block7 : (List.range' 490 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block8 : (List.range' 560 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block9 : (List.range' 630 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block10 : (List.range' 700 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block11 : (List.range' 770 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_block12 : (List.range' 840 70).all edgeCheck = true := by
  decide +kernel

theorem edgeCheck_all (q : ℕ) (hq : q < 910) : edgeCheck q = true := by
  have hall : ∀ k < 13, (List.range' (70 * k) 70).all edgeCheck = true := by
    intro k hk
    interval_cases k
    exacts [edgeCheck_block0, edgeCheck_block1, edgeCheck_block2, edgeCheck_block3,
      edgeCheck_block4, edgeCheck_block5, edgeCheck_block6, edgeCheck_block7, edgeCheck_block8,
      edgeCheck_block9, edgeCheck_block10, edgeCheck_block11, edgeCheck_block12]
  have h := hall (q / 70) (by omega)
  rw [List.all_eq_true] at h
  exact h q (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem sessionCheck_all : sessionList.all sessionCheck = true := by
  decide +kernel

theorem edgeSum_eq {q : ℕ} (hq : q < 910) (hd : q ∉ deleted) : edgeSum q = 157 * denominator := by
  have h := edgeCheck_all q hq
  simp only [edgeCheck, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd (List.contains_iff_mem.1 h) hd
  · exact h

theorem sessionSum_eq {q : ℕ} (hq : q ∈ sessionList) : sessionSum q = 147 * denominator := by
  have h := List.all_eq_true.1 sessionCheck_all q hq
  simpa [sessionCheck] using h

end B0152.BravermanHe
