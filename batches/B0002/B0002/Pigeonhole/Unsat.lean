import B0002.Pigeonhole.Cook

namespace B0002

open B0002.Statements

theorem phpUnsat : PhpUnsat := by
  rintro n ⟨a, ha⟩
  have h : ∀ i < n + 1, ∃ j < n, a (pvar n i j) = true := fun i hi => by
    simpa [clauseHolds, litHolds, pigeonClause] using
      ha _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hi)))
  choose! f hf1 hf2 using h
  have key : ∀ p < n + 1, ∀ q < n + 1, p < q → f p ≠ f q := fun p hp q hq hlt hfe => by
    have := ha _ (List.mem_append_right _ (mem_holes.2 ⟨p, hp, q, hq, hlt, f p, hf1 p hp, rfl⟩))
    simp [clauseHolds, litHolds, holeClause] at this
    grind
  obtain ⟨p, hp, q, hq, hne, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (n + 1)) (t := Finset.range n) (by simp)
    fun i hi => Finset.mem_range.2 (hf1 i (Finset.mem_range.1 hi))
  simp at hp hq
  grind

end B0002
