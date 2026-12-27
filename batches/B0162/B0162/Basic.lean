module

public import B0162.Statements.Main
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace B0162

open Finset Matrix

variable {I J : Type*}

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem zmod_two_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide

theorem zmod_two_add_eq_one_of_ne {a b : ZMod 2} (h : a ≠ b) : a + b = 1 := by
  revert a b; decide

theorem zmod_two_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a; decide

theorem zmod_two_eq_zero_of_ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 := by
  revert a; decide

theorem zmod_two_add_add {a b c d : ZMod 2} (h : a + b = c + d) : a + c = b + d := by
  revert a b c d; decide

theorem vec_add_self (x : J → ZMod 2) : x + x = 0 :=
  funext fun j => CharTwo.add_self_eq_zero (x j)

theorem isCompletion_canonicalCompletion {F : Type*} [Zero F] (A : PartialMatrix F I J) :
    IsCompletion A (canonicalCompletion A) := by
  intro i j a h
  simp [canonicalCompletion, h]

theorem minRank_le {F : Type*} [Field F] [Fintype J] {A : PartialMatrix F I J}
    {M : Matrix I J F} (hM : IsCompletion A M) : minRank A ≤ M.rank :=
  Nat.sInf_le ⟨M, hM, rfl⟩

theorem exists_rank_eq_minRank {F : Type*} [Field F] [Fintype J] (A : PartialMatrix F I J) :
    ∃ M, IsCompletion A M ∧ M.rank = minRank A :=
  Nat.sInf_mem (s := {r | ∃ M, IsCompletion A M ∧ M.rank = r})
    ⟨_, canonicalCompletion A, isCompletion_canonicalCompletion A, rfl⟩

theorem mulVec_apply_eq {F : Type*} [CommRing F] [Fintype J] {A : PartialMatrix F I J}
    {M M' : Matrix I J F} (hM : IsCompletion A M) (hM' : IsCompletion A M') (i : I)
    {z : J → F} (hz : ∀ j, A i j = none → z j = 0) : (M *ᵥ z) i = (M' *ᵥ z) i := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : A i j with
  | none => simp [hz j h]
  | some a => rw [hM i j a h, hM' i j a h]

theorem zero_notMem_generatingSet [Fintype J] (A : PartialMatrix (ZMod 2) I J) :
    (0 : J → ZMod 2) ∉ generatingSet A := by
  rintro ⟨i, -, h⟩
  simp at h

theorem addCayley_adj_iff {V : Type*} [AddCommGroup V] (hV : ∀ x : V, x + x = 0) (G : Set V)
    (h0 : (0 : V) ∉ G) (x y : V) : (SimpleGraph.addCayley G).Adj x y ↔ x + y ∈ G := by
  rw [SimpleGraph.addCayley_adj']
  constructor
  · rintro ⟨-, g, hg, h | h⟩
    · have e : g = x + y := by rw [← h, ← add_assoc, hV, zero_add]
      exact e ▸ hg
    · have e : g = x + y := by rw [h, add_comm y g, add_assoc, hV, add_zero]
      exact e ▸ hg
  · intro h
    refine ⟨fun hxy => h0 ?_, x + y, h, Or.inl ?_⟩
    · rwa [hxy, hV] at h
    · rw [← add_assoc, hV, zero_add]

theorem adj_iff [Fintype J] (A : PartialMatrix (ZMod 2) I J) (x y : J → ZMod 2) :
    (SimpleGraph.addCayley (generatingSet A)).Adj x y ↔ x + y ∈ generatingSet A :=
  addCayley_adj_iff vec_add_self _ (zero_notMem_generatingSet A) x y

theorem mem_generatingSet_single [Fintype J] [DecidableEq J] {A : PartialMatrix (ZMod 2) I J}
    {i : I} {j : J} (h : A i j = some 1) : Pi.single j 1 ∈ generatingSet A := by
  refine ⟨i, fun j' hj' => ?_, ?_⟩
  · have : j' ≠ j := by rintro rfl; rw [h] at hj'; exact Option.some_ne_none _ hj'
    simp [this]
  · simp [canonicalCompletion, h]

theorem solutions_independent [Fintype I] [Fintype J] [DecidableEq J]
    {A : PartialMatrix (ZMod 2) I J} {M : Matrix I J (ZMod 2)} {f : I → (J → ZMod 2) → ZMod 2}
    (hM : IsCompletion A M) (hf : Consistent A f) :
    ∀ x ∈ solutions M f, ∀ y ∈ solutions M f, x + y ∉ generatingSet A := by
  rintro x hx y hy ⟨i, hz, h1⟩
  simp only [solutions, mem_filter, mem_univ, true_and] at hx hy
  have hagree : ∀ j, A i j = none → x j = y j := fun j hj =>
    zmod_two_eq_of_add_eq_zero (hz j hj)
  have e1 : (M *ᵥ x) i = f i x := congrFun hx i
  have e2 : (M *ᵥ y) i = f i y := congrFun hy i
  rw [mulVec_apply_eq (isCompletion_canonicalCompletion A) hM i hz, mulVec_add, Pi.add_apply,
    e1, e2, hf i x y hagree, CharTwo.add_self_eq_zero] at h1
  exact zero_ne_one h1

theorem card_mul_card_le [Fintype J] [DecidableEq J] (A : PartialMatrix (ZMod 2) I J)
    (Q L : Finset (J → ZMod 2)) (hQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → x + y ∈ generatingSet A)
    (hL : ∀ x ∈ L, ∀ y ∈ L, x + y ∉ generatingSet A) :
    Q.card * L.card ≤ 2 ^ Fintype.card J := by
  rw [← card_product]
  have h : (Q ×ˢ L).card ≤ (univ : Finset (J → ZMod 2)).card := by
    refine card_le_card_of_injOn (fun p => p.1 + p.2) (by simp) ?_
    rintro ⟨q, l⟩ hp ⟨q', l'⟩ hp' h
    simp only [coe_product, Set.mem_prod, mem_coe] at hp hp' h
    by_cases hq : q = q'
    · subst hq
      simp [add_left_cancel h]
    · exfalso
      have e : q + q' = l + l' := funext fun j => zmod_two_add_add (congrFun h j)
      exact hL l hp.2 l' hp'.2 (e ▸ hQ q hp.1 q' hp'.1 hq)
  simpa using h

theorem exists_solutions_superset [Fintype I] [Fintype J] [DecidableEq J]
    (A : PartialMatrix (ZMod 2) I J) (L : Set (J → ZMod 2))
    (hL : ∀ x ∈ L, ∀ y ∈ L, x + y ∉ generatingSet A) :
    ∃ f, Consistent A f ∧ ∀ x ∈ L, x ∈ solutions (canonicalCompletion A) f := by
  classical
  have key : ∀ i y y', y ∈ L → y' ∈ L → (∀ j, A i j = none → y j = y' j) →
      (canonicalCompletion A *ᵥ y) i = (canonicalCompletion A *ᵥ y') i := by
    intro i y y' hy hy' h
    by_contra hne
    refine hL y hy y' hy' ⟨i, fun j hj => ?_, ?_⟩
    · simp [h j hj, CharTwo.add_self_eq_zero]
    · rw [mulVec_add, Pi.add_apply]
      exact zmod_two_add_eq_one_of_ne hne
  refine ⟨fun i x => if h : ∃ y ∈ L, ∀ j, A i j = none → y j = x j then
    (canonicalCompletion A *ᵥ h.choose) i else 0, ?_, ?_⟩
  · intro i x x' hxx'
    dsimp only
    have hiff : (∃ y ∈ L, ∀ j, A i j = none → y j = x j) ↔
        (∃ y ∈ L, ∀ j, A i j = none → y j = x' j) :=
      ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, fun j hj => (h j hj).trans (hxx' j hj)⟩,
        fun ⟨y, hy, h⟩ => ⟨y, hy, fun j hj => (h j hj).trans (hxx' j hj).symm⟩⟩
    by_cases h : ∃ y ∈ L, ∀ j, A i j = none → y j = x j
    · have h' := hiff.1 h
      rw [dite_eq_left h, dite_eq_left h']
      exact key i _ _ h.choose_spec.1 h'.choose_spec.1 fun j hj =>
        (h.choose_spec.2 j hj).trans ((hxx' j hj).trans (h'.choose_spec.2 j hj).symm)
    · rw [dite_eq_right h, dite_eq_right (mt hiff.2 h)]
  · intro x hx
    simp only [solutions, mem_filter, mem_univ, true_and]
    funext i
    have h : ∃ y ∈ L, ∀ j, A i j = none → y j = x j := ⟨x, hx, fun _ _ => rfl⟩
    rw [dite_eq_left h]
    exact (key i _ _ h.choose_spec.1 hx h.choose_spec.2).symm

end B0162
