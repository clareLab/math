module

public import B0178.Valuation.Rank3
public import B0178.Valuation.Translation

@[expose] public section

open B0178

namespace B0181

variable {α R : Type} [DecidableEq α] [AddCommGroup R] [LinearOrder R]
  {M : Matroid α} {ν : Finset α → R}

theorem exists_initialBases_of_equal_costs [Fintype α] [IsOrderedAddMonoid R]
    (hν : IsMatroidValuation M ν) {B : Finset α} (hb : M.IsBase ↑B) (d : α → R) :
    ∃ a : α → R, B ∈ initialBases M ν a ∧ (∀ i ∈ B, a i = d i) ∧
      ∀ j ∉ B, ∀ t : R, (∀ i ∈ B, M.IsBase ↑(insert j (B.erase i)) →
        ν (insert j (B.erase i)) + d i = t) →
        ∀ i ∈ B, M.IsBase ↑(insert j (B.erase i)) →
          insert j (B.erase i) ∈ initialBases M ν a ∧ a j = t - ν B := by
  classical
  let f (j i : α) := ν (insert j (B.erase i)) + d i
  let s (j : α) := B.filter fun i => M.IsBase ↑(insert j (B.erase i))
  have hex (j : α) : ∃ t : R, (∀ i ∈ s j, t ≤ f j i) ∧
      ((s j).Nonempty → ∃ k ∈ s j, t = f j k) := by
    by_cases h : (s j).Nonempty
    · obtain ⟨i, hi, hmin⟩ := (s j).exists_min_image (f j) h
      exact ⟨_, hmin, fun _ => ⟨i, hi, rfl⟩⟩
    · exact ⟨0, fun i hi => (h ⟨i, hi⟩).elim, fun h' => (h h').elim⟩
  choose r hr ht using hex
  let a := fun j => if j ∈ B then d j else r j - ν B
  have ha (i : α) (hi : i ∈ B) : a i = d i := ite_eq_left hi
  have he (i : α) (hi : i ∈ B) (j : α) (hj : j ∉ B) :
      ν (insert j (B.erase i)) - ∑ k ∈ insert j (B.erase i), a k =
        ν B - ∑ k ∈ B, a k + (f j i - r j) := by
    rw [sum_insert_erase_of_mem a hi hj, ha i hi, show a j = r j - ν B from ite_eq_right hj]
    unfold f
    abel
  have hB : B ∈ initialBases M ν a := by
    apply mem_initialBases_of_forall_exchange hν a hb
    intro i hi j hj hij
    rw [he i hi j hj]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (hr j i (Finset.mem_filter.mpr ⟨hi, hij⟩)))
  refine ⟨a, hB, ha, fun j hj t h i hi hij => ?_⟩
  obtain ⟨k, hk, hk'⟩ := ht j ⟨i, Finset.mem_filter.mpr ⟨hi, hij⟩⟩
  have heq := hk'.trans (h k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2)
  rw [mem_initialBases_iff_of_mem hB, he i hi j hj, heq, show f j i = t from h i hi hij,
    sub_self, add_zero]
  exact ⟨⟨hij, rfl⟩, by simp [a, hj, heq]⟩

theorem exists_initialBases_triple [Fintype α] [IsOrderedAddMonoid R]
    (hν : IsMatroidValuation M ν) {o u v : α} (hou : o ≠ u) (hov : o ≠ v) (huv : u ≠ v)
    (hb : M.IsBase ↑({o, u, v} : Finset α)) (d e : R) :
    ∃ a : α → R, {o, u, v} ∈ initialBases M ν a ∧ a u = e ∧ a v = 0 ∧
      ∀ j : α, j ≠ o → j ≠ u → j ≠ v → ∀ t : R,
        (M.IsBase ↑({j, u, v} : Finset α) → ν {j, u, v} + d = t) →
        (M.IsBase ↑({j, o, v} : Finset α) → ν {j, o, v} + e = t) →
        (M.IsBase ↑({j, o, u} : Finset α) → ν {j, o, u} = t) →
        (M.IsBase ↑({j, u, v} : Finset α) → {j, u, v} ∈ initialBases M ν a) ∧
        (M.IsBase ↑({j, o, v} : Finset α) → {j, o, v} ∈ initialBases M ν a ∧
          a j = t - ν {o, u, v}) ∧
        (M.IsBase ↑({j, o, u} : Finset α) → {j, o, u} ∈ initialBases M ν a) := by
  let w := fun i => if i = o then d else if i = u then e else 0
  obtain ⟨a, ha, hw, h⟩ := exists_initialBases_of_equal_costs hν hb w
  have ho : w o = d := by simp [w]
  have hu : w u = e := by simp [w, hou.symm]
  have hv : w v = 0 := by simp [w, hov.symm, huv.symm]
  refine ⟨a, ha, (hw u (by simp)).trans hu, (hw v (by simp)).trans hv,
    fun j hjo hju hjv t h₁ h₂ h₃ => ?_⟩
  have H := h j (by simp [hjo, hju, hjv]) t (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [erase_triple_left hou hov, ho]
      exact h₁
    · rw [erase_triple_mid hou huv, hu]
      exact h₂
    · rw [erase_triple_right hov huv, hv, add_zero]
      exact h₃)
  have H₁ := H o (by simp)
  have H₂ := H u (by simp)
  have H₃ := H v (by simp)
  rw [erase_triple_left hou hov] at H₁
  rw [erase_triple_mid hou huv] at H₂
  rw [erase_triple_right hov huv] at H₃
  exact ⟨fun h => (H₁ h).1, H₂, fun h => (H₃ h).1⟩

end B0181
