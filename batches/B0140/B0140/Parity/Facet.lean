module

public import B0140.Parity.Spanning
public import B0047.Five.Star

@[expose] public section

namespace B0140

open B0047

variable {L : Type} [Fintype L] [DecidableEq L]

theorem mem_span_of_parity_cover {F : (Finset L → ℝ) → ℝ} (hF : IsLinearMap ℝ F)
    {u : Finset L → ℝ} (hu : F u ≠ 0)
    (hcover : ∀ E : Finset L, E.Nonempty → E.card % 2 = 0 →
      parityTable E ∈ Submodule.span ℝ {s | IsMinCutTable s ∧ F s = 0} ⊔ Submodule.span ℝ {u})
    {t : Finset L → ℝ} (ht : IsSymTable t) (hFt : F t = 0) :
    t ∈ Submodule.span ℝ {s | IsMinCutTable s ∧ F s = 0} := by
  have hspan : Submodule.span ℝ
      {s | ∃ E : Finset L, E.Nonempty ∧ E.card % 2 = 0 ∧ s = parityTable E} ≤
      Submodule.span ℝ {s | IsMinCutTable s ∧ F s = 0} ⊔ Submodule.span ℝ {u} := by
    refine Submodule.span_le.mpr ?_
    rintro s ⟨E, hne, he, rfl⟩
    exact hcover E hne he
  obtain ⟨s, hs, v, hv, rfl⟩ := Submodule.mem_sup.mp (hspan (mem_span_parityTable ht))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hker : Submodule.span ℝ {s | IsMinCutTable s ∧ F s = 0} ≤
      LinearMap.ker (IsLinearMap.mk' F hF) :=
    Submodule.span_le.mpr fun s hs => LinearMap.mem_ker.mpr hs.2
  have hFs : F s = 0 := LinearMap.mem_ker.mp (hker hs)
  rw [hF.map_add, hF.map_smul, smul_eq_mul, hFs, zero_add] at hFt
  have hc : c = 0 := by
    rcases mul_eq_zero.mp hFt with h | h
    · exact h
    · exact absurd h hu
  rw [hc, zero_smul, add_zero]
  exact hs

def pairWeight (i j : L) (a : L) : ℝ := (if a = i then 1 else 0) + if a = j then 1 else 0

theorem parityTable_pair {i j : L} (hij : i ≠ j) :
    parityTable {i, j} = fun S => min (∑ a ∈ S, pairWeight i j a) (∑ a ∈ Sᶜ, pairWeight i j a) := by
  funext S
  have hS : ∀ T : Finset L, ∑ a ∈ T, pairWeight i j a =
      (if i ∈ T then 1 else 0) + if j ∈ T then 1 else 0 := by
    intro T
    simp only [pairWeight, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [hS, hS, parityTable]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · have e : S ∩ {i, j} = {i, j} := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl) <;> simp_all
    rw [e, Finset.card_pair hij]
    simp [hi, hj]
  · have e : S ∩ {i, j} = {i} := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl⟩
        · rfl
        · exact absurd h hj
      · rintro rfl
        exact ⟨hi, Or.inl rfl⟩
    rw [e, Finset.card_singleton]
    simp [hi, hj]
  · have e : S ∩ {i, j} = {j} := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl⟩
        · exact absurd h hi
        · rfl
      · rintro rfl
        exact ⟨hj, Or.inr rfl⟩
    rw [e, Finset.card_singleton]
    simp [hi, hj]
  · have e : S ∩ {i, j} = ∅ := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro h (rfl | rfl)
      · exact hi h
      · exact hj h
    rw [e, Finset.card_empty]
    simp [hi, hj]

theorem isMinCutTable_parityTable_pair {i j : L} (hij : i ≠ j) :
    IsMinCutTable (parityTable {i, j}) := by
  rw [parityTable_pair hij]
  refine isMinCutTable_star _ fun a => ?_
  unfold pairWeight
  split_ifs <;> norm_num

end B0140
