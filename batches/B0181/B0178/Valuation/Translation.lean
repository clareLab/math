module

public import B0178.Valuation.Initial

@[expose] public section

noncomputable section

namespace B0178

variable {α R : Type} [Fintype α] [DecidableEq α] [AddCommGroup R] [LinearOrder R]
  [IsOrderedAddMonoid R] {M : Matroid α} {ν : Finset α → R}

theorem exists_initialBases_of_bounds (hν : IsMatroidValuation M ν) {B : Finset α}
    (hB : M.IsBase ↑B) (d t : α → R) :
    ∃ a : α → R, B ∈ initialBases M ν a ∧
      ∀ j ∉ B, (∀ i ∈ B, M.IsBase ↑(insert j (B.erase i)) →
        t j ≤ ν (insert j (B.erase i)) + d i) →
        ∀ i ∈ B, M.IsBase ↑(insert j (B.erase i)) →
          t j = ν (insert j (B.erase i)) + d i →
          insert j (B.erase i) ∈ initialBases M ν a := by
  classical
  let f (j i : α) := ν (insert j (B.erase i)) + d i
  let S (j : α) := B.filter fun i => M.IsBase ↑(insert j (B.erase i))
  have hex (j : α) : ∃ r : R, (∀ i ∈ S j, r ≤ f j i) ∧
      ((∀ i ∈ S j, t j ≤ f j i) → r = t j) := by
    by_cases h : ∀ i ∈ S j, t j ≤ f j i
    · exact ⟨_, h, fun _ => rfl⟩
    · have hne : (S j).Nonempty := by
        by_contra hem
        exact h (fun i hi => (hem ⟨i, hi⟩).elim)
      obtain ⟨i, -, hi⟩ := (S j).exists_min_image (f j) hne
      exact ⟨_, hi, fun ht => (h ht).elim⟩
  choose r hr ht using hex
  let a := fun j => if j ∈ B then d j else r j - ν B
  have he (i : α) (hi : i ∈ B) (j : α) (hj : j ∉ B) :
      ν (insert j (B.erase i)) - ∑ k ∈ insert j (B.erase i), a k =
        ν B - ∑ k ∈ B, a k + (f j i - r j) := by
    rw [sum_insert_erase_of_mem a hi hj, show a i = d i by simp [a, hi],
      show a j = r j - ν B by simp [a, hj]]
    unfold f
    abel
  have hb : B ∈ initialBases M ν a := by
    apply mem_initialBases_of_forall_exchange hν a hB
    intro i hi j hj hij
    rw [he i hi j hj]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (hr j i (Finset.mem_filter.mpr ⟨hi, hij⟩)))
  refine ⟨a, hb, ?_⟩
  intro j hj h i hi hij htj
  have hj' := ht j fun k hk =>
    h k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
  rw [mem_initialBases_iff_of_mem hb, he i hi j hj, hj', show t j = f j i from htj,
    sub_self, add_zero]
  exact ⟨hij, rfl⟩

end B0178
