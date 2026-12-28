module

public import B0174.Integer.Triple

@[expose] public section

namespace B0174

open Matrix Finset Statements

noncomputable section

section Permutation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem isTotallyUnimodular_pmat_perm (τ : Equiv.Perm ι) :
    (pmat ℤ fun j => some (τ j)).IsTotallyUnimodular := by
  refine isTotallyUnimodular_of_columns _ (fun i j => ?_) (fun j i i' hi hi' => ?_)
    (fun j i i' hi _ => ?_)
  · rw [pmat_apply]
    split_ifs <;> simp
  · rw [pmat_apply] at hi hi'
    split_ifs at hi hi' with h1 h2 <;> simp_all
  · rw [pmat_apply] at hi
    split_ifs at hi

theorem inv_pmat_perm (τ : Equiv.Perm ι) :
    (pmat ℤ fun j => some (τ j))⁻¹ = pmat ℤ fun j => some (τ.symm j) := by
  refine inv_eq_right_inv ?_
  rw [pmat_mul]
  simp only [Option.bind_some, Equiv.apply_symm_apply]
  exact pmat_some

theorem card_row_pmat_perm_le (τ : Equiv.Perm ι) (i : ι) :
    (Finset.univ.filter fun j => (pmat ℤ fun j => some (τ j)) i j ≠ 0).card ≤ 11 := by
  refine (Finset.card_le_one.mpr fun a ha b hb => ?_).trans (by norm_num)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pmat_apply, ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not, Option.some.injEq] at ha hb
  exact τ.injective (ha.trans hb.symm)

theorem card_col_pmat_perm_le (τ : Equiv.Perm ι) (j : ι) :
    (Finset.univ.filter fun i => (pmat ℤ fun j => some (τ j)) i j ≠ 0).card ≤ 11 := by
  refine (Finset.card_le_one.mpr fun a ha b hb => ?_).trans (by norm_num)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pmat_apply, ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not, Option.some.injEq] at ha hb
  exact ha.symm.trans hb

end Permutation

section Graded

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (step : Monomial → Option (Monomial × Fin 5)) (β : Fin 5 → V → Option V)
  (hstep : ∀ t t' b, step t = some (t', b) → t'.deg = t.deg + 1)
  (hβ : ∀ b v v' w, β b v = some w → β b v' = some w → v = v')

omit [DecidableEq V] [DecidableEq E] in
include hstep hβ in
theorem card_row_le_of_descendant (Z : Matrix (Monomial × V ⊕ E) (Monomial × V ⊕ E) ℤ)
    (hZ : ∀ i j, Z i j ≠ 0 → ∃ n, iteratePartial (gradedMap step β) n j = some i)
    (i : Monomial × V ⊕ E) : (Finset.univ.filter fun j => Z i j ≠ 0).card ≤ 11 := by
  refine (card_filter_le_of_injOn _ gradedLabel fun j j' hj hj' hl => ?_).trans
    (by rw [card_monomial])
  obtain ⟨n, hn⟩ := hZ i j hj
  obtain ⟨n', hn'⟩ := hZ i j' hj'
  exact gradedLabel_injOn_descendants step β hstep hβ i j j' n n' hn hn' hl

omit [DecidableEq V] [DecidableEq E] in
include hstep in
theorem card_col_le_of_descendant (Z : Matrix (Monomial × V ⊕ E) (Monomial × V ⊕ E) ℤ)
    (hZ : ∀ i j, Z i j ≠ 0 → ∃ n, iteratePartial (gradedMap step β) n j = some i)
    (j : Monomial × V ⊕ E) : (Finset.univ.filter fun i => Z i j ≠ 0).card ≤ 11 := by
  refine (card_filter_le_of_injOn _ gradedLabel fun i i' hi hi' hl => ?_).trans
    (by rw [card_monomial])
  obtain ⟨n, hn⟩ := hZ i j hi
  obtain ⟨n', hn'⟩ := hZ i' j hi'
  exact gradedLabel_injOn_ancestors step β hstep j i i' n n' hn hn' hl

omit [Fintype V] [Fintype E] in
theorem one_add_pmat_descendant (i j : Monomial × V ⊕ E)
    (h : (1 + pmat ℤ (gradedMap step β)) i j ≠ 0) :
    ∃ n, iteratePartial (gradedMap step β) n j = some i := by
  rcases one_add_pmat_ne_zero (gradedMap step β) i j h with rfl | h'
  · exact ⟨0, rfl⟩
  · exact ⟨1, by rw [iteratePartial_one]; exact h'⟩

end Graded

section Concrete

variable {p : ℕ} [Fact p.Prime] {s h e : ℕ} [NeZero s]

theorem xMap_deg (j i : gradedIndexType p s e) (hji : xMap p s h e j = some i) :
    totalDeg i = totalDeg j + 1 :=
  gradedMap_deg xStep (baseMap p s h) (fun _ _ _ hs => xStep_deg hs) j i hji

theorem yMap_deg (j i : gradedIndexType p s e) (hji : yMap p s h e j = some i) :
    totalDeg i = totalDeg j + 1 :=
  gradedMap_deg yStep (baseMap p s h) (fun _ _ _ hs => yStep_deg hs) j i hji

theorem inv_intX : (intX p s h e)⁻¹ = pmatInverse (xMap p s h e) 4 :=
  inv_one_add_pmat _ totalDeg xMap_deg 4 totalDeg_le

theorem inv_intY : (intY p s h e)⁻¹ = pmatInverse (yMap p s h e) 4 :=
  inv_one_add_pmat _ totalDeg yMap_deg 4 totalDeg_le

theorem inv_intT : (intT p s e)⁻¹ = pmat ℤ fun j => some ((cyclicShift p s e).symm j) :=
  inv_pmat_perm _

theorem intX_entries (i j : gradedIndexType p s e) :
    intX p s h e i j = 0 ∨ intX p s h e i j = 1 :=
  one_add_pmat_zero_or_one _ xMap_ne_self i j

theorem intY_entries (i j : gradedIndexType p s e) :
    intY p s h e i j = 0 ∨ intY p s h e i j = 1 :=
  one_add_pmat_zero_or_one _ yMap_ne_self i j

theorem intTriple_unimodular_counts :
    ∀ Z ∈ ({intT p s e, intX p s h e, intY p s h e, (intT p s e)⁻¹, (intX p s h e)⁻¹,
        (intY p s h e)⁻¹} : Set (Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ)),
      Z.IsTotallyUnimodular ∧
      (∀ i, (Finset.univ.filter fun j => Z i j ≠ 0).card ≤ 11) ∧
      (∀ j, (Finset.univ.filter fun i => Z i j ≠ 0).card ≤ 11) := by
  have hxs : ∀ t t' b, xStep t = some (t', b) → t'.deg = t.deg + 1 :=
    fun t t' b hs => xStep_deg hs
  have hys : ∀ t t' b, yStep t = some (t', b) → t'.deg = t.deg + 1 :=
    fun t t' b hs => yStep_deg hs
  have hβ := baseMap_injective (p := p) (s := s) (h := h)
  intro Z hZ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
  rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨isTotallyUnimodular_pmat_perm _, card_row_pmat_perm_le _, card_col_pmat_perm_le _⟩
  · exact ⟨isTotallyUnimodular_one_add_pmat _ totalDeg xMap_deg,
      card_row_le_of_descendant xStep _ hxs hβ _ (one_add_pmat_descendant xStep _),
      card_col_le_of_descendant xStep _ hxs _ (one_add_pmat_descendant xStep _)⟩
  · exact ⟨isTotallyUnimodular_one_add_pmat _ totalDeg yMap_deg,
      card_row_le_of_descendant yStep _ hys hβ _ (one_add_pmat_descendant yStep _),
      card_col_le_of_descendant yStep _ hys _ (one_add_pmat_descendant yStep _)⟩
  · rw [inv_intT]
    exact ⟨isTotallyUnimodular_pmat_perm _, card_row_pmat_perm_le _, card_col_pmat_perm_le _⟩
  · rw [inv_intX]
    exact ⟨isTotallyUnimodular_pmatInverse _ totalDeg xMap_deg 4 totalDeg_le,
      card_row_le_of_descendant xStep _ hxs hβ _
        (pmatInverse_ne_zero _ totalDeg xMap_deg 4 totalDeg_le),
      card_col_le_of_descendant xStep _ hxs _
        (pmatInverse_ne_zero _ totalDeg xMap_deg 4 totalDeg_le)⟩
  · rw [inv_intY]
    exact ⟨isTotallyUnimodular_pmatInverse _ totalDeg yMap_deg 4 totalDeg_le,
      card_row_le_of_descendant yStep _ hys hβ _
        (pmatInverse_ne_zero _ totalDeg yMap_deg 4 totalDeg_le),
      card_col_le_of_descendant yStep _ hys _
        (pmatInverse_ne_zero _ totalDeg yMap_deg 4 totalDeg_le)⟩

end Concrete

end

end B0174
