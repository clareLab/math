module

public import B0086.Bound
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace B0086

universe u v w

theorem idxOf_map_of_injective {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (a : α) :
    ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    by_cases h : b = a
    · rw [h, List.map_cons, List.idxOf_cons_self, List.idxOf_cons_self]
    · rw [List.map_cons, List.idxOf_cons_ne _ (hf.ne h), List.idxOf_cons_ne _ h,
        idxOf_map_of_injective hf a l]

namespace DecisionTree

open MvPolynomial

variable {K : Type v} [Field K] {O : Type w} {d : ℕ}

theorem totalDegree_X_sub_C (i : Fin d) (c : K) :
    (X i - C c : MvPolynomial (Fin d) K).totalDegree = 1 := by
  refine le_antisymm ((totalDegree_sub_C_le _ _).trans (totalDegree_X i).le) ?_
  have h := totalDegree_add (X i - C c : MvPolynomial (Fin d) K) (C c)
  rw [sub_add_cancel, totalDegree_X, totalDegree_C] at h
  have := le_max_iff.1 h
  omega

noncomputable def linearSearch (i : Fin d) (k : K → DecisionTree (Fin d) K O) :
    List K → DecisionTree (Fin d) K O
  | [] => k 0
  | [c] => k c
  | c :: c' :: cs => node (X i - C c) (k c) (linearSearch i k (c' :: cs))

theorem linearSearch_spec [DecidableEq K] (i : Fin d) (k : K → DecisionTree (Fin d) K O)
    (x : Fin d → K) : ∀ l : List K, x i ∈ l →
      (linearSearch i k l).output x = (k (x i)).output x ∧
        (linearSearch i k l).cost x = l.idxOf (x i) + (k (x i)).cost x
  | [], h => by simp at h
  | [c], h => by
    rw [List.mem_singleton] at h
    rw [linearSearch, h, List.idxOf_cons_self]
    exact ⟨rfl, (zero_add _).symm⟩
  | c :: c' :: cs, h => by
    by_cases hc : x i = c
    · have h0 : eval x (X i - C c) = 0 := by simp [hc]
      rw [linearSearch, output_node_of_eq h0, cost_node_of_eq h0, hc, List.idxOf_cons_self]
      exact ⟨rfl, (zero_add _).symm⟩
    · have h0 : eval x (X i - C c) ≠ 0 := by
        simp only [map_sub, eval_X, eval_C, ne_eq, sub_eq_zero]
        exact hc
      have hmem : x i ∈ c' :: cs := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd h' hc
        · exact h'
      obtain ⟨h1, h2⟩ := linearSearch_spec i k x (c' :: cs) hmem
      rw [linearSearch, output_node_of_ne h0, cost_node_of_ne h0, h1, h2,
        List.idxOf_cons_ne _ (Ne.symm hc), totalDegree_X_sub_C]
      exact ⟨rfl, by omega⟩

theorem linearSearch_affineTests (i : Fin d) (k : K → DecisionTree (Fin d) K O)
    (hk : ∀ c, (k c).AffineTests) : ∀ l : List K, (linearSearch i k l).AffineTests
  | [] => hk 0
  | [c] => hk c
  | c :: c' :: cs => by
    rw [linearSearch]
    exact ⟨(totalDegree_X_sub_C i c).le, hk c, linearSearch_affineTests i k hk (c' :: cs)⟩

noncomputable def linearSearchAll (vals : List K) :
    List (Fin d) → (Fin d → K) → DecisionTree (Fin d) K (Fin d → K)
  | [], y => leaf y
  | i :: is, y => linearSearch i (fun c => linearSearchAll vals is (Function.update y i c)) vals

theorem linearSearchAll_spec [DecidableEq K] (vals : List K) (x : Fin d → K)
    (hx : ∀ i, x i ∈ vals) :
    ∀ (is : List (Fin d)) (y : Fin d → K),
      (linearSearchAll vals is y).output x = (fun j => if j ∈ is then x j else y j) ∧
        (linearSearchAll vals is y).cost x = (is.map fun i => vals.idxOf (x i)).sum
  | [], y => by
    rw [linearSearchAll]
    exact ⟨funext fun j => by simp [output], rfl⟩
  | i :: is, y => by
    obtain ⟨h1, h2⟩ :=
      linearSearch_spec i (fun c => linearSearchAll vals is (Function.update y i c)) x vals (hx i)
    obtain ⟨h3, h4⟩ := linearSearchAll_spec vals x hx is (Function.update y i (x i))
    rw [linearSearchAll, h1, h2, h3, h4]
    refine ⟨funext fun j => ?_, by simp only [List.map_cons, List.sum_cons]⟩
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

theorem linearSearchAll_affineTests (vals : List K) :
    ∀ (is : List (Fin d)) (y : Fin d → K), (linearSearchAll vals is y).AffineTests
  | [], _ => trivial
  | i :: is, y => by
    rw [linearSearchAll]
    exact linearSearch_affineTests i _ (fun c => linearSearchAll_affineTests vals is _) vals

variable [Fintype K]

noncomputable def linearSearchTree (ι : K ≃ Fin (Fintype.card K)) :
    DecisionTree (Fin d) K (Fin d → K) :=
  linearSearchAll ((List.finRange (Fintype.card K)).map ι.symm) (List.finRange d) 0

theorem linearSearchTree_spec (ι : K ≃ Fin (Fintype.card K)) (x : Fin d → K) :
    (linearSearchTree ι).output x = x ∧ (linearSearchTree ι).cost x = ∑ i, (ι (x i) : ℕ) := by
  classical
  have hx : ∀ i, x i ∈ (List.finRange (Fintype.card K)).map ι.symm := fun i =>
    List.mem_map.2 ⟨ι (x i), List.mem_finRange _, ι.symm_apply_apply _⟩
  obtain ⟨h1, h2⟩ := linearSearchAll_spec _ x hx (List.finRange d) 0
  refine ⟨?_, ?_⟩
  · rw [linearSearchTree, h1]
    funext j
    simp
  · rw [linearSearchTree, h2, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    conv_lhs => rw [← ι.symm_apply_apply (x i)]
    rw [idxOf_map_of_injective ι.symm.injective, List.idxOf_finRange]

theorem linearSearchTree_affineTests (ι : K ≃ Fin (Fintype.card K)) :
    (linearSearchTree (d := d) ι).AffineTests :=
  linearSearchAll_affineTests _ _ _

theorem card_filter_linearSearchTree (ι : K ≃ Fin (Fintype.card K)) (m : ℕ) :
    (Finset.univ.filter fun x : Fin d → K => (linearSearchTree ι).cost x ≤ m).card =
      boundedSumCount (Fintype.card K) d m := by
  unfold boundedSumCount
  refine Finset.card_nbij' (fun x j => ι (x j)) (fun a j => ι.symm (a j)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rwa [(linearSearchTree_spec ι x).2] at hx
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    rw [(linearSearchTree_spec ι _).2]
    simpa using ha
  · intro x _
    funext j
    simp
  · intro a _
    funext j
    simp

end DecisionTree

end B0086
