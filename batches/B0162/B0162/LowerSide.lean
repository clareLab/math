module

public import B0162.Basic

@[expose] public section

namespace B0162

open Finset Matrix

variable {m n : ℕ}

theorem isCompletion_zero_of_forall {I J : Type*} {A : PartialMatrix (ZMod 2) I J}
    (h : ∀ i j, A i j ≠ some 1) : IsCompletion A 0 := by
  intro i j a hij
  rcases zmod_two_cases a with rfl | rfl
  · rfl
  · exact absurd hij (h i j)

theorem eq_zero_of_rank_eq_zero {M : Matrix (Fin m) (Fin n) (ZMod 2)} (h : M.rank = 0) :
    M = 0 := by
  have hr : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h
  have hz : M.mulVecLin = 0 := LinearMap.range_eq_bot.1 hr
  funext i j
  have := congrFun (LinearMap.congr_fun hz (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

theorem minRank_eq_zero_iff (A : PartialMatrix (ZMod 2) (Fin m) (Fin n)) :
    minRank A = 0 ↔ generatingSet A = ∅ := by
  constructor
  · intro h
    obtain ⟨M, hM, hr⟩ := exists_rank_eq_minRank A
    have h0 : M = 0 := eq_zero_of_rank_eq_zero (hr.trans h)
    subst h0
    refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨i, hz, h1⟩ => ?_
    rw [mulVec_apply_eq (isCompletion_canonicalCompletion A) hM i hz] at h1
    simp at h1
  · intro h
    have h1 : ∀ i j, A i j ≠ some 1 := fun i j hij => by
      have := mem_generatingSet_single hij
      rw [h] at this
      exact this
    have := minRank_le (isCompletion_zero_of_forall h1)
    rw [rank_zero] at this
    omega

theorem exists_mem_generatingSet {A : PartialMatrix (ZMod 2) (Fin m) (Fin n)}
    (h : 1 ≤ minRank A) : ∃ i j, A i j = some 1 := by
  by_contra hne
  push Not at hne
  have := minRank_le (isCompletion_zero_of_forall hne)
  rw [rank_zero] at this
  omega

theorem isNClique_two {V : Type*} [AddCommGroup V] [DecidableEq V] (hV : ∀ x : V, x + x = 0)
    (G : Set V) (h0 : (0 : V) ∉ G) {a : V} (ha : a ∈ G) :
    (SimpleGraph.addCayley G).IsNClique 2 {0, a} := by
  have hne : (0 : V) ≠ a := fun h => h0 (h ▸ ha)
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, card_pair hne⟩
  rw [coe_pair, SimpleGraph.isClique_pair]
  intro _
  rw [addCayley_adj_iff hV G h0, zero_add]
  exact ha

theorem isNClique_four {V : Type*} [AddCommGroup V] [DecidableEq V] (hV : ∀ x : V, x + x = 0)
    (G : Set V) (h0 : (0 : V) ∉ G) {a b : V} (ha : a ∈ G) (hb : b ∈ G) (hab : a + b ∈ G) :
    (SimpleGraph.addCayley G).IsNClique 4 {0, a, b, a + b} := by
  have e1 : a + (a + b) = b := by rw [← add_assoc, hV, zero_add]
  have e2 : b + (a + b) = a := by rw [add_comm a b, ← add_assoc, hV, zero_add]
  have e3 : a + b + a = b := by rw [add_comm a b, add_assoc, hV, add_zero]
  have e4 : a + b + b = a := by rw [add_assoc, hV, add_zero]
  have e5 : b + a = a + b := add_comm b a
  have n1 : (0 : V) ≠ a := fun h => h0 (h ▸ ha)
  have n2 : (0 : V) ≠ b := fun h => h0 (h ▸ hb)
  have n3 : (0 : V) ≠ a + b := fun h => h0 (h ▸ hab)
  have n4 : a ≠ b := fun h => h0 (by rw [h, hV] at hab; exact hab)
  have n5 : a ≠ a + b := fun h => n2 (by rw [← e1, ← h, hV])
  have n6 : b ≠ a + b := fun h => n1 (by rw [← e2, ← h, hV])
  rw [SimpleGraph.isNClique_iff]
  constructor
  · intro x hx y hy hxy
    rw [addCayley_adj_iff hV G h0]
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | assumption
      | (simp only [zero_add, add_zero, e1, e2, e3, e4, e5]; assumption)
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_pair n6] <;>
      simp only [mem_insert, mem_singleton, not_or] <;>
      first
      | exact ⟨n1, n2, n3⟩
      | exact ⟨n4, n5⟩

theorem minRank_le_one (A : PartialMatrix (ZMod 2) (Fin m) (Fin n))
    (h : ∀ i a b, A i a = some 0 → A i b = some 1 → ∀ i', A i' a ≠ some 1) : minRank A ≤ 1 := by
  classical
  let c : Fin m → ZMod 2 := fun i => if ∃ b, A i b = some 1 then 1 else 0
  let act : Fin n → ZMod 2 := fun j => if ∃ i, A i j = some 1 then 1 else 0
  let X : Matrix (Fin m) (Fin 1) (ZMod 2) := Matrix.of fun i _ => c i
  let Y : Matrix (Fin 1) (Fin n) (ZMod 2) := Matrix.of fun _ j => act j
  have hXY : ∀ i j, (X * Y) i j = c i * act j := fun i j => by
    rw [Matrix.mul_apply]
    simp [X, Y]
  have hc : IsCompletion A (X * Y) := by
    intro i j a hij
    rw [hXY]
    rcases zmod_two_cases a with rfl | rfl
    · by_cases hj : ∃ i', A i' j = some 1
      · have hci : ¬ ∃ b, A i b = some 1 := fun ⟨b, hb⟩ =>
          absurd hj.choose_spec (h i j b hij hb _)
        simp [c, hci]
      · simp [act, hj]
    · have h1 : ∃ b, A i b = some 1 := ⟨j, hij⟩
      have h2 : ∃ i', A i' j = some 1 := ⟨i, hij⟩
      simp [c, act, h1, h2]
  have := minRank_le hc
  have h2 : (X * Y).rank ≤ 1 := (rank_mul_le_left X Y).trans (by simpa using rank_le_card_width X)
  omega

theorem exists_four_clique {A : PartialMatrix (ZMod 2) (Fin m) (Fin n)} (h : 2 ≤ minRank A) :
    ∃ s, (SimpleGraph.addCayley (generatingSet A)).IsNClique 4 s := by
  have hex : ∃ i a b, A i a = some 0 ∧ A i b = some 1 ∧ ∃ i', A i' a = some 1 := by
    by_contra hne
    push Not at hne
    have := minRank_le_one A fun i a b ha hb i' => hne i a b ha hb i'
    omega
  obtain ⟨i, a, b, ha, hb, i', ha'⟩ := hex
  refine ⟨_, isNClique_four vec_add_self _ (zero_notMem_generatingSet A)
    (mem_generatingSet_single ha') (mem_generatingSet_single hb) ⟨i, fun j hj => ?_, ?_⟩⟩
  · have hja : j ≠ a := by rintro rfl; rw [ha] at hj; exact Option.some_ne_none _ hj
    have hjb : j ≠ b := by rintro rfl; rw [hb] at hj; exact Option.some_ne_none _ hj
    simp [hja, hjb]
  · simp [mulVec_add, canonicalCompletion, ha, hb]

theorem lower_side : ∀ (m n : ℕ) (A : PartialMatrix (ZMod 2) (Fin m) (Fin n)),
    (minRank A = 0 ↔ generatingSet A = ∅) ∧
    (minRank A = 0 → ∃ M f, IsCompletion A M ∧ Consistent A f ∧ (solutions M f).card = 2 ^ n) ∧
    (1 ≤ minRank A → (∃ s, (SimpleGraph.addCayley (generatingSet A)).IsNClique 2 s) ∧
      ∀ M f, IsCompletion A M → Consistent A f → 2 * (solutions M f).card ≤ 2 ^ n) ∧
    (2 ≤ minRank A → (∃ s, (SimpleGraph.addCayley (generatingSet A)).IsNClique 4 s) ∧
      ∀ M f, IsCompletion A M → Consistent A f → 4 * (solutions M f).card ≤ 2 ^ n) := by
  intro m n A
  refine ⟨minRank_eq_zero_iff A, fun h0 => ?_, fun h1 => ?_, fun h2 => ⟨exists_four_clique h2, ?_⟩⟩
  · have hz : ∀ i j, A i j ≠ some 1 := by
      intro i j hij
      have := mem_generatingSet_single hij
      rw [(minRank_eq_zero_iff A).1 h0] at this
      exact this
    refine ⟨0, fun _ _ => 0, isCompletion_zero_of_forall hz, fun _ _ _ _ => rfl, ?_⟩
    have : solutions (0 : Matrix (Fin m) (Fin n) (ZMod 2)) (fun _ _ => 0) = univ := by
      ext x
      simp only [solutions, mem_filter, mem_univ, true_and, iff_true]
      funext i
      simp
    simp [this]
  · obtain ⟨i, j, hij⟩ := exists_mem_generatingSet h1
    refine ⟨⟨_, isNClique_two vec_add_self _ (zero_notMem_generatingSet A)
      (mem_generatingSet_single hij)⟩, fun M f hM hf => ?_⟩
    have := card_mul_card_le A {0, Pi.single j 1} (solutions M f) ?_ (solutions_independent hM hf)
    · have h2 : ({0, Pi.single j 1} : Finset (Fin n → ZMod 2)).card = 2 := by
        refine card_pair fun h => ?_
        have := congrFun h j
        simp at this
      simpa [h2] using this
    · intro x hx y hy hxy
      rw [← adj_iff]
      exact (isNClique_two vec_add_self _ (zero_notMem_generatingSet A)
        (mem_generatingSet_single hij)).isClique hx hy hxy
  · intro M f hM hf
    obtain ⟨s, hs⟩ := exists_four_clique h2
    have := card_mul_card_le A s (solutions M f) (fun x hx y hy hxy => by
      rw [← adj_iff]; exact hs.isClique hx hy hxy) (solutions_independent hM hf)
    simpa [hs.card_eq] using this

theorem exists_minRank_one : ∃ (n : ℕ) (A : PartialMatrix (ZMod 2) (Fin 1) (Fin n)),
    minRank A = 1 ∧ (SimpleGraph.addCayley (generatingSet A)).CliqueFree 3 ∧
    ∃ M f, IsCompletion A M ∧ Consistent A f ∧ 2 * (solutions M f).card = 2 ^ n := by
  let A : PartialMatrix (ZMod 2) (Fin 1) (Fin 1) := fun _ _ => some 1
  have hc : IsCompletion A 1 := by
    intro i j a h
    simp only [A, Option.some.injEq] at h
    subst h
    rw [Subsingleton.elim i j, one_apply_eq]
  refine ⟨1, A, ?_, SimpleGraph.cliqueFree_of_card_lt (by simp), 1, fun _ _ => 0, hc,
    fun _ _ _ _ => rfl, ?_⟩
  · have h1 := minRank_le hc
    rw [rank_one, Fintype.card_fin] at h1
    have h0 : minRank A ≠ 0 := fun h => by
      have := mem_generatingSet_single (A := A) (i := 0) (j := 0) rfl
      rw [(minRank_eq_zero_iff A).1 h] at this
      exact this
    omega
  · have : solutions (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (fun _ _ => 0) = {0} := by
      ext x
      simp only [solutions, mem_filter, mem_univ, true_and, one_mulVec, mem_singleton]
      rfl
    simp [this]

end B0162
