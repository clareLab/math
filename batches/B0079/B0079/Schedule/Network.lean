module

public import B0079.Schedule.Transfer

@[expose] public section

namespace B0079

noncomputable section
universe u

section Code

variable {N : GraphNetwork} {F : Type u} [Field F] {b h : ℕ} (C : ScheduledCode F N b h)

def edgeOf (t : C.ι) : N.graph.edgeSet := ⟨s(C.sender t, C.receiver t), C.adj t⟩

def sortedTransmissions : List C.ι :=
  (Finset.univ : Finset C.ι).toList.mergeSort fun a b => decide (C.time a ≤ C.time b)

theorem mem_sortedTransmissions (t : C.ι) : t ∈ sortedTransmissions C :=
  (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ t))

theorem pairwise_sortedTransmissions :
    (sortedTransmissions C).Pairwise fun a b => decide (C.time a ≤ C.time b) :=
  List.pairwise_mergeSort (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _

end Code

end

end B0079
