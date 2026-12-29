module

public import B0178.Valuation.Initial

@[expose] public section

open B0178

namespace B0181

variable {α : Type} [DecidableEq α] {M : Matroid α} {ν : Finset α → ℤ}
  {a : α → ℤ} {B C : Finset α}

omit [DecidableEq α] in
theorem initialBases_nonempty [Fintype α] (M : Matroid α) (ν : Finset α → ℤ) (a : α → ℤ) :
    (initialBases M ν a).Nonempty := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  let T := Finset.univ.filter fun C : Finset α => M.IsBase ↑C
  have ht : T.Nonempty := ⟨(Set.toFinite B).toFinset, by simp [T, hB]⟩
  obtain ⟨C, hc, hm⟩ := T.exists_min_image (fun C => ν C - ∑ i ∈ C, a i) ht
  exact ⟨C, (Finset.mem_filter.mp hc).2, fun D hd =>
    hm D (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)⟩

theorem sum_add_single (a : α → ℤ) (B : Finset α) (j : α) :
    ∑ i ∈ B, (a + Pi.single j 1 : α → ℤ) i = (∑ i ∈ B, a i) + if j ∈ B then 1 else 0 := by
  simp [Pi.single_apply, Finset.sum_add_distrib, Finset.sum_ite_eq']

theorem initialBases_unit_step [Fintype α] (M : Matroid α) (ν : Finset α → ℤ) (a : α → ℤ)
    (j : α) :
    ∃ B, B ∈ initialBases M ν a ∧ B ∈ initialBases M ν (a + Pi.single j 1) ∧
      (∀ C ∈ initialBases M ν a, j ∈ C → j ∈ B) ∧
      (∀ C ∈ initialBases M ν (a + Pi.single j 1), j ∈ B → j ∈ C) := by
  by_cases h : ∃ B ∈ initialBases M ν a, j ∈ B
  · obtain ⟨B, hB, hj⟩ := h
    refine ⟨B, hB, ⟨hB.1, ?_⟩, fun _ _ _ => hj, ?_⟩
    · intro C hC
      have := hB.2 C hC
      rw [sum_add_single, sum_add_single, ite_eq_left hj]
      split <;> omega
    · intro C hc _
      have h₁ := hB.2 C hc.1
      have h₂ := hc.2 B hB.1
      rw [sum_add_single, sum_add_single, ite_eq_left hj] at h₂
      by_contra hn
      rw [ite_eq_right hn] at h₂
      omega
  · push Not at h
    obtain ⟨B, hB⟩ := initialBases_nonempty M ν a
    refine ⟨B, hB, ⟨hB.1, ?_⟩, fun C hc hj => (h C hc hj).elim,
      fun _ _ hj => (h B hB hj).elim⟩
    intro C hc
    have h₁ := hB.2 C hc
    rw [sum_add_single, sum_add_single, ite_eq_right (h B hB)]
    split_ifs with hj
    · have hne : ν C - ∑ i ∈ C, a i ≠ ν B - ∑ i ∈ B, a i := fun he =>
        h C ((mem_initialBases_iff_of_mem hB).mpr ⟨hc, he⟩) hj
      omega
    · omega

theorem mem_initialBases_add_single_iff {j : α} (ha : B ∈ initialBases M ν a)
    (hb : B ∈ initialBases M ν (a + Pi.single j 1)) (h : j ∈ C ↔ j ∈ B) :
    C ∈ initialBases M ν (a + Pi.single j 1) ↔ C ∈ initialBases M ν a := by
  rw [mem_initialBases_iff_of_mem hb, mem_initialBases_iff_of_mem ha, sum_add_single,
    sum_add_single, if_congr h rfl rfl]
  exact and_congr_right fun _ => by omega

end B0181
