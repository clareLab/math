module

public import B0140.Family.Evaluation
public import B0140.Construction.Merges

@[expose] public section

namespace B0140

open B0047

def separatingTable {L : Type} [Fintype L] [DecidableEq L] (A X : Finset L) : ℤ :=
  if X = A ∨ X = Aᶜ then 1 else 0

theorem separatingTable_compl {L : Type} [Fintype L] [DecidableEq L] (A X : Finset L) :
    separatingTable A Xᶜ = separatingTable A X := by
  unfold separatingTable
  have h : (Xᶜ = A ∨ Xᶜ = Aᶜ) ↔ (X = A ∨ X = Aᶜ) := by
    constructor <;> rintro (h | h)
    · exact Or.inr (by rw [← h, compl_compl])
    · exact Or.inl (compl_inj_iff.mp h)
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, compl_compl])
  by_cases hX : X = A ∨ X = Aᶜ
  · rw [ite_eq_left (h.mpr hX), ite_eq_left hX]
  · rw [ite_eq_right (fun h' => hX (h.mp h')), ite_eq_right hX]

theorem exists_separating_small (k : ℕ) (hk : k ≤ 4) : ∀ i j : Label k, i ≠ j →
    ∃ A ∈ (familyLeft k).map Prod.snd, (i ∈ A ↔ j ∉ A) ∧
      familyFInt k (separatingTable A) ≠ 0 := by
  interval_cases k <;> decide +kernel

theorem exists_separating (k : ℕ) {i j : Label k} (hij : i ≠ j) :
    ∃ x : Finset (Label k) → ℝ, IsSymTable x ∧ (∀ X, (i ∈ X ↔ j ∈ X) → x X = 0) ∧
      familyF k x ≠ 0 := by
  obtain ⟨k', hk', e, he, hcov⟩ := exists_tailEmbedding k {i, j}
  have hcount := tailCount_le_card ({i, j} : Finset (Label k))
  have h2 := Finset.card_le_two (a := i) (b := j)
  obtain ⟨i', rfl⟩ := hcov i (by simp)
  obtain ⟨j', rfl⟩ := hcov j (by simp)
  have hij' : i' ≠ j' := fun h => hij (by rw [h])
  obtain ⟨A, -, hA, hF⟩ := exists_separating_small k' (by omega) i' j' hij'
  have hmem : ∀ X, (i' ∈ preimageSet e X ↔ e i' ∈ X) ∧ (j' ∈ preimageSet e X ↔ e j' ∈ X) :=
    fun X => by simp [preimageSet]
  refine ⟨pullbackTable e fun X => (separatingTable A X : ℝ), ⟨?_, fun X => ?_⟩,
    fun X hX => ?_, ?_⟩
  · rw [pullbackTable, preimageSet_empty, separatingTable, ite_eq_right, Int.cast_zero]
    rintro (h | h)
    · rw [← h] at hA
      simp at hA
    · have hA' : A = Finset.univ := by rw [← compl_compl A, ← h, Finset.compl_empty]
      rw [hA'] at hA
      simp at hA
  · rw [pullbackTable, pullbackTable, preimageSet_compl, separatingTable_compl]
  · rw [pullbackTable, separatingTable, ite_eq_right, Int.cast_zero]
    have h1 := hmem X
    rintro (h | h)
    · rw [h] at h1
      tauto
    · rw [h, Finset.mem_compl, Finset.mem_compl] at h1
      tauto
  · rw [he.familyF_pullbackTable, familyF_intCast]
    exact_mod_cast hF

end B0140
