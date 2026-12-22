module

public import B0010.Agree
public import B0010.Graph.Exists
public import B0010.LowerBound
public import B0010.Upper.Steps

@[expose] public section

namespace B0010

open B0010.Statements B0010.Encoding

theorem extend_nil {n : ℕ} (F : CNF n) : extend F ([] : CNF (n + 0)) = F := by
  have e : ∀ c : Clause n, embedClause 0 c = c := fun c => by
    unfold embedClause
    exact (List.map_congr_left (g := id) fun l _ => rfl).trans (List.map_id c)
  unfold extend
  rw [List.append_nil]
  exact (List.map_congr_left (g := id) fun c _ => e c).trans (List.map_id F)

theorem not_rejectsWithin_formula {t N : ℕ} (G : CycleUnion N) {k : ℕ} (hk : 1 ≤ k)
    (hN : 1200 * k ≤ N) (hG : Robust G (N / 100)) (ht : 1 ≤ t) :
    ¬ RejectsWithin (formula t G) k (t - 1) := by
  have h := lowerBound G hk hN hG ht ([] : CNF (numVars t G + 0))
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun _ _ hc => by simp at hc⟩
  rwa [extend_nil] at h

theorem roundHierarchyWithCollapse : RoundHierarchyWithCollapse := by
  refine ⟨sizeConstant, fun k t N hk ht hN => ?_⟩
  obtain ⟨G, hG⟩ := exists_robust (N := N) (by omega)
  have hv := card_vars_bounds t G (by omega)
  have hc := card_clauses_bounds t G (by omega)
  exact ⟨numVars t G, formula t G, Upper.unsatisfiable_formula, width_le_three t G,
    occurrences_le_five t G, hv.1, hv.2, hc.1, hc.2,
    ⟨not_rejectsWithin_formula G (by omega) hN hG (by omega),
      Upper.rejectsWithin_formula (by omega)⟩,
    fun m G' hdef => lowerBound G (by omega) hN hG (by omega) G' hdef,
    collapse t G hk (Upper.momentStep (by omega)) (Upper.unitsForced (by omega))⟩

end B0010
