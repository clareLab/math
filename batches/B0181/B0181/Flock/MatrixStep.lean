module

public import B0181.Flock.NormalizedMatrix
public import B0181.Valuation.UnitStep

@[expose] public section

open B0178

namespace B0181

open scoped Classical

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {M : Matroid α} {ν : Finset α → ℤ} {B : Finset α} {a : α → ℤ} {j : α}

omit [Fintype α] in
theorem zeroAt_normalizedMatrix (σ : K ≃+* K) (c : Finset α → α → α → K)
    (ha : B ∈ initialBases M ν a) (hb : B ∈ initialBases M ν (a + Pi.single j 1))
    (h₁ : ∀ C ∈ initialBases M ν a, j ∈ C → j ∈ B)
    (h₂ : ∀ C ∈ initialBases M ν (a + Pi.single j 1), j ∈ B → j ∈ C)
    (i : α) (hi : i ∈ B) :
    zeroAt K j (normalizedMatrix M ν σ c (a + Pi.single j 1) B i) =
      if i = j then 0 else normalizedMatrix M ν σ c a B i := by
  funext k
  rw [zeroAt_apply]
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl, Pi.zero_apply]
    by_cases hkj : k = j
    · simp [hkj]
    · have hnot : insert k (B.erase j) ∉ initialBases M ν (a + Pi.single j 1) :=
        fun h => (by simp [Ne.symm hkj] : j ∉ insert k (B.erase j)) (h₂ _ h hi)
      simp [normalizedMatrix, hkj, hnot]
  rw [ite_eq_right hij]
  by_cases hkj : k = j
  · subst k
    rw [ite_eq_left rfl]
    by_cases hj : j ∈ B
    · simp [normalizedMatrix, hj, Ne.symm hij]
    · have hnot : insert j (B.erase i) ∉ initialBases M ν a :=
        fun h => hj (h₁ _ h (Finset.mem_insert_self _ _))
      simp [normalizedMatrix, hj, hnot]
  have hmem : j ∈ insert k (B.erase i) ↔ j ∈ B := by
    simp [Ne.symm hkj, Ne.symm hij]
  simp only [ite_eq_right hkj, normalizedMatrix, mem_initialBases_add_single_iff ha hb hmem,
    Pi.add_apply, Pi.single_apply, ite_eq_right hij, add_zero]

omit [Fintype α] in
theorem inf_ker_eq_map_of_rows {W U : Submodule K (α → K)}
    (hw : Function.Bijective (restrictTo W ↑B)) (hu : Function.Bijective (restrictTo U ↑B))
    (h : ∀ i ∈ B, zeroAt K j (normalizedRow hu i) =
      if i = j then 0 else normalizedRow hw i) :
    W ⊓ LinearMap.ker (LinearMap.proj j) = U.map (zeroAt K j) := by
  apply le_antisymm
  · rintro w ⟨hw', hj⟩
    change w j = 0 at hj
    refine ⟨∑ i ∈ B, w i • normalizedRow hu i,
      U.sum_mem fun i _ => U.smul_mem _ (normalizedRow_mem hu i), ?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) (sum_smul_normalizedRow hw hw')
    intro i hi
    rw [map_smul, h i hi]
    split_ifs with he
    · simp [he, hj]
    · rfl
  · rintro _ ⟨u, hmem, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← sum_smul_normalizedRow hu hmem, map_sum]
      apply W.sum_mem
      intro i hi
      rw [map_smul, h i hi]
      apply W.smul_mem
      split
      · exact W.zero_mem
      · exact normalizedRow_mem hw i
    · change zeroAt K j u j = 0
      simp [zeroAt_apply]

omit [Fintype α] in
theorem normalizedRow_of_matrixSpace {W : Submodule K (α → K)} (σ : K ≃+* K)
    (c : Finset α → α → α → K) (hB : Function.Bijective (restrictTo W ↑B))
    (he : matrixSpace B (normalizedMatrix M ν σ c a B) = W) (i : α) (hi : i ∈ B) :
    normalizedRow hB i = normalizedMatrix M ν σ c a B i := by
  symm
  apply normalizedRow_unique hB
  · rw [← he]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  · exact fun k hk => by simp [normalizedMatrix, hk]

theorem inf_ker_eq_map_of_normalizedMatrix {V : (α → ℤ) → Submodule K (α → K)}
    (σ : K ≃+* K) (c : Finset α → α → α → K)
    (hb : ∀ a (B : Finset α), B ∈ initialBases M ν a →
      Function.Bijective (restrictTo (V a) ↑B))
    (he : ∀ a B, B ∈ initialBases M ν a → matrixSpace B (normalizedMatrix M ν σ c a B) = V a)
    (a : α → ℤ) (j : α) : V a ⊓ LinearMap.ker (LinearMap.proj j) =
      (V (a + Pi.single j 1)).map (zeroAt K j) := by
  obtain ⟨B, ha, hd, h₁, h₂⟩ := initialBases_unit_step M ν a j
  apply inf_ker_eq_map_of_rows (hb _ _ ha) (hb _ _ hd)
  intro i hi
  rw [normalizedRow_of_matrixSpace σ c _ (he _ _ hd) i hi,
    normalizedRow_of_matrixSpace σ c _ (he _ _ ha) i hi]
  exact zeroAt_normalizedMatrix σ c ha hd h₁ h₂ i hi

end B0181
