module

public import B0178.Representation.RowSpace
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace B0178

variable {α R : Type} [DecidableEq α] [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem sum_insert_erase_of_mem (a : α → R) {B : Finset α} {i j : α} (hi : i ∈ B)
    (hj : j ∉ B) : ∑ k ∈ insert j (B.erase i), a k = ∑ k ∈ B, a k - a i + a j := by
  rw [Finset.sum_insert (fun h => hj (Finset.mem_of_mem_erase h)), Finset.sum_erase_eq_sub hi]
  abel

theorem isMatroidValuation_sub {M : Matroid α} {ν : Finset α → R} (hν : IsMatroidValuation M ν)
    (a : α → R) : IsMatroidValuation M fun B => ν B - ∑ k ∈ B, a k := by
  intro B C hB hC i hi
  obtain ⟨j, hj, h1, h2, h3⟩ := hν B C hB hC i hi
  refine ⟨j, hj, h1, h2, ?_⟩
  rw [Finset.mem_sdiff] at hi hj
  beta_reduce
  rw [sum_insert_erase_of_mem a hi.1 hj.2, sum_insert_erase_of_mem a hj.1 hi.2]
  calc _ = (ν (insert j (B.erase i)) + ν (insert i (C.erase j))) -
        (∑ k ∈ B, a k + ∑ k ∈ C, a k) := by abel
    _ ≤ (ν B + ν C) - (∑ k ∈ B, a k + ∑ k ∈ C, a k) := sub_le_sub_right h3 _
    _ = _ := by abel

omit [DecidableEq α] [IsOrderedAddMonoid R] in
theorem initialBases_sub (M : Matroid α) (ν : Finset α → R) (a b : α → R) :
    initialBases M (fun B => ν B - ∑ k ∈ B, a k) b = initialBases M ν (a + b) := by
  ext B
  simp only [initialBases, Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib, sub_sub]

omit [DecidableEq α] [IsOrderedAddMonoid R] in
theorem initialBases_eq_of_eq_sum {M : Matroid α} {ν : Finset α → R} {h : α → R} {c : R}
    (hν : ∀ B : Finset α, M.IsBase ↑B → ν B = ∑ i ∈ B, h i + c) :
    initialBases M ν h = {B : Finset α | M.IsBase ↑B} := by
  ext B
  simp only [initialBases, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro hB C hC
  rw [hν B hB, hν C hC, add_sub_cancel_left, add_sub_cancel_left]

omit [DecidableEq α] [IsOrderedAddMonoid R] in
theorem mem_initialBases_iff_of_mem {M : Matroid α} {ν : Finset α → R} {a : α → R}
    {B C : Finset α} (hB : B ∈ initialBases M ν a) :
    C ∈ initialBases M ν a ↔ M.IsBase ↑C ∧ ν C - ∑ k ∈ C, a k = ν B - ∑ k ∈ B, a k := by
  constructor
  · intro hC
    exact ⟨hC.1, le_antisymm (hC.2 B hB.1) (hB.2 C hC.1)⟩
  · rintro ⟨hC, heq⟩
    exact ⟨hC, fun D hD => heq ▸ hB.2 D hD⟩

variable [Fintype α]

theorem mem_initialBases_of_forall_exchange {M : Matroid α} {ν : Finset α → R}
    (hν : IsMatroidValuation M ν) (a : α → R) {B : Finset α} (hB : M.IsBase ↑B)
    (h : ∀ i ∈ B, ∀ j ∉ B, M.IsBase ↑(insert j (B.erase i)) →
      ν B - ∑ k ∈ B, a k ≤ ν (insert j (B.erase i)) - ∑ k ∈ insert j (B.erase i), a k) :
    B ∈ initialBases M ν a := by
  classical
  set f : Finset α → R := fun C => ν C - ∑ k ∈ C, a k with hfdef
  have hf : IsMatroidValuation M f := isMatroidValuation_sub hν a
  obtain ⟨C₀, hC₀, hmin⟩ := (Finset.univ.filter fun C : Finset α => M.IsBase ↑C).exists_min_image
    f ⟨B, by simp [hB]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC₀ hmin
  obtain ⟨C, hC, hCmin⟩ := (Finset.univ.filter fun C : Finset α =>
    M.IsBase ↑C ∧ f C = f C₀).exists_min_image (fun C => (C \ B).card) ⟨C₀, by simp [hC₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC hCmin
  have hCB : C \ B = ∅ := by
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨j, hj, h1, h2, h3⟩ := hf C B hC.1 hB i hi
    rw [Finset.mem_sdiff] at hi hj
    have hloc : f B ≤ f (insert i (B.erase j)) := h j hj.1 i hi.2 h2
    have hle : f (insert j (C.erase i)) ≤ f C :=
      le_of_add_le_add_right (h3.trans (add_le_add le_rfl hloc))
    have hC' : f (insert j (C.erase i)) = f C₀ :=
      le_antisymm (hle.trans hC.2.le) (hmin _ h1)
    have hcard := hCmin (insert j (C.erase i)) ⟨h1, hC'⟩
    have hset : insert j (C.erase i) \ B = (C \ B).erase i := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxi, hxC⟩, hxB⟩
        · exact (hxB hj.1).elim
        · exact ⟨hxi, hxC, hxB⟩
      · rintro ⟨hxi, hxC, hxB⟩
        exact ⟨Or.inr ⟨hxi, hxC⟩, hxB⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_sdiff.2 hi)] at hcard
    have hpos : 0 < (C \ B).card := Finset.card_pos.2 ⟨i, Finset.mem_sdiff.2 hi⟩
    omega
  have hCsub : (C : Set α) ⊆ ↑B := by
    intro x hx
    by_contra hxB
    have : x ∈ C \ B := Finset.mem_sdiff.2 ⟨hx, hxB⟩
    rw [hCB] at this
    exact Finset.notMem_empty x this
  have hCeq : C = B := Finset.coe_inj.1 (hC.1.eq_of_subset_isBase hB hCsub)
  subst hCeq
  exact ⟨hB, fun D hD => hC.2.le.trans (hmin D hD)⟩

omit [DecidableEq α] in
theorem linearCharacteristicSetOfBases_isBase {M : Matroid α} (hE : M.E = Set.univ) :
    linearCharacteristicSetOfBases {B : Finset α | M.IsBase ↑B} = linearCharacteristicSet M := by
  ext c
  constructor
  · rintro ⟨K, _, m, v, rfl, hv⟩
    refine ⟨K, inferInstance, m, v, rfl, indep_iff_of_isBase_iff fun B => ?_⟩
    have := hv (Set.toFinite B).toFinset
    change M.IsBase ↑((Set.toFinite B).toFinset) ↔
      LinearIndepOn K v ↑((Set.toFinite B).toFinset) ∧ _ at this
    rw [Set.Finite.coe_toFinset] at this
    exact this
  · rintro ⟨K, _, m, v, rfl, hv⟩
    exact ⟨K, inferInstance, m, v, rfl, fun B => isBase_iff_of_linear hE hv ↑B⟩

end B0178
