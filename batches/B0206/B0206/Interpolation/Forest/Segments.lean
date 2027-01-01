module

public import B0206.Interpolation.Forest.Shape
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Preorder.Finite

@[expose] public section

noncomputable section

namespace B0206.Interpolation

open Finset

theorem greedy_marking_aux (S : ForestShape) :
    ∀ (k : ℕ) (P : Finset (S.Node × S.Node)) (t : ℝ), P.card = k →
      (∀ I ∈ P, S.IsAncestor I.1 I.2) →
      (∀ D ⊆ P, (D : Set (S.Node × S.Node)).PairwiseDisjoint (fun I => S.segment I.1 I.2) →
        (D.card : ℝ) < t) →
      ∃ M : Finset S.Node, (M.card : ℝ) < t ∧ ∀ I ∈ P, ∃ w ∈ M, w ∈ S.segment I.1 I.2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro P t hk hP hD
    rcases P.eq_empty_or_nonempty with hPe | hPne
    · refine ⟨∅, ?_, ?_⟩
      · have h := hD ∅ (empty_subset _) (by simp)
        simpa using h
      · intro I hI
        rw [hPe] at hI
        simp at hI
    · obtain ⟨I₀, hI₀, hmax⟩ := exists_max_image P (fun I => S.rank I.1) hPne
      have hu₀ : I₀.1 ∈ S.segment I₀.1 I₀.2 := mem_segment.2 ⟨isAncestor_refl _, hP I₀ hI₀⟩
      set Q := P.filter (fun I => I₀.1 ∉ S.segment I.1 I.2) with hQ
      have hI₀Q : I₀ ∉ Q := fun h => (mem_filter.1 h).2 hu₀
      have hQP : Q ⊂ P := ⟨filter_subset _ _, fun h => hI₀Q (h hI₀)⟩
      have hdisj : ∀ I ∈ Q, Disjoint (S.segment I₀.1 I₀.2) (S.segment I.1 I.2) := by
        intro I hI
        rw [Finset.disjoint_left]
        intro w hw₀ hw
        obtain ⟨hIP, hun⟩ := mem_filter.1 hI
        rw [mem_segment] at hw₀ hw
        have h1 : S.IsAncestor I.1 I₀.1 := isAncestor_of_rank_le hw.1 hw₀.1 (hmax I hIP)
        exact hun (mem_segment.2 ⟨h1, isAncestor_trans hw₀.1 hw.2⟩)
      have hQD : ∀ D ⊆ Q, (D : Set (S.Node × S.Node)).PairwiseDisjoint
          (fun I => S.segment I.1 I.2) → (D.card : ℝ) < t - 1 := by
        intro D hDQ hDd
        have hI₀D : I₀ ∉ D := fun h => hI₀Q (hDQ h)
        have hsub : insert I₀ D ⊆ P := insert_subset hI₀ (hDQ.trans (filter_subset _ _))
        have hpd : (↑(insert I₀ D) : Set (S.Node × S.Node)).PairwiseDisjoint
            (fun I => S.segment I.1 I.2) := by
          rw [coe_insert]
          exact hDd.insert fun J hJ _ => hdisj J (hDQ hJ)
        have h := hD _ hsub hpd
        rw [card_insert_of_notMem hI₀D] at h
        push_cast at h
        linarith
      obtain ⟨M', hM'c, hM'⟩ := ih Q.card (hk ▸ card_lt_card hQP) Q (t - 1) rfl
        (fun I hI => hP I (mem_filter.1 hI).1) hQD
      refine ⟨insert I₀.1 M', ?_, ?_⟩
      · have h1 : ((insert I₀.1 M').card : ℝ) ≤ M'.card + 1 := by
          exact_mod_cast card_insert_le I₀.1 M'
        linarith
      · intro I hI
        by_cases h : I₀.1 ∈ S.segment I.1 I.2
        · exact ⟨I₀.1, mem_insert_self _ _, h⟩
        · obtain ⟨w, hw, hwI⟩ := hM' I (mem_filter.2 ⟨hI, h⟩)
          exact ⟨w, mem_insert_of_mem hw, hwI⟩

theorem greedy_marking (S : ForestShape) (P : Finset (S.Node × S.Node)) (t : ℝ)
    (hP : ∀ I ∈ P, S.IsAncestor I.1 I.2)
    (hD : ∀ D ⊆ P, (D : Set (S.Node × S.Node)).PairwiseDisjoint (fun I => S.segment I.1 I.2) →
      (D.card : ℝ) < t) :
    ∃ M : Finset S.Node, (M.card : ℝ) < t ∧ ∀ I ∈ P, ∃ w ∈ M, w ∈ S.segment I.1 I.2 :=
  greedy_marking_aux S P.card P t rfl hP hD

end B0206.Interpolation
