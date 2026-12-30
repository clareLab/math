module

public import B0194.Rank.ArrowRank

@[expose] public noncomputable section

namespace B0194.TriangularSystem

open PP Matrix

universe u

variable {R : Type u} [Ring R] (D : TriangularSystem R)
  {κ μ ν α : Type} [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α]

variable (A : Matrix μ κ R) (s : Finset D.I)

theorem matching_le (hc : ∀ i ∈ s, D.Compatible i) (hs : Set.InjOn D.source s)
    (ht : Set.InjOn D.target s) :
    ∑ i ∈ s, (D.vertexRank (D.target i)).rankOf (A.map (D.arrow i)) ≤ D.value A := by
  classical
  apply D.le_value
  intro b
  let f (e : D.E) := (Fintype.card κ : ℝ) - length (D.edgeRank e) (b.input e)
  let g (v : D.V) := length (D.vertexRank v) (b.output v)
  have he : ∑ i ∈ s, f (D.source i) ≤ ∑ e, f e := by
    rw [← Finset.sum_image hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun e _ _ => sub_nonneg.mpr (length_bounds _ (b.input_pp e)).2)
  have hv : ∑ i ∈ s, g (D.target i) ≤ ∑ v, g v := by
    rw [← Finset.sum_image ht]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => (length_bounds _ (b.output_pp v)).1)
  refine le_trans ?_ (add_le_add he hv)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hp, hl⟩ := length_scalars (D.inclusion i) _ _ (hc i hi) (b.input_pp (D.source i))
  have h := rankOf_le_of_maps (D.vertexRank (D.target i)) (A.map (D.arrow i)) hp
    (b.output_pp (D.target i)) (b.maps i)
  rwa [hl] at h

theorem value_le_of_rows (he : ∀ e, A.map (D.edge e) = 0)
    (hv : ∀ v, A.map (D.vertex v) = 0) (B : ∀ v, Matrix μ κ (D.T v))
    (ha : ∀ i, A.map (D.arrow i) = 0 ∨ A.map (D.arrow i) = B (D.target i)) :
    D.value A ≤ ∑ v, (D.vertexRank v).rankOf (B v) := by
  let b : D.Bound A := {
    input := fun _ => ⊤
    output := fun v => image (linearRelation (B v))
    input_pp := fun _ => definable_top
    output_pp := fun v => (split_image (D.vertexRank v)
      (admissible_linearRelation (D.vertexRank v) _).pp).1
    kill := by
      intro e M x _
      rw [he]
      exact zero_act x
    range := by
      intro v M x
      rw [hv, zero_act]
      exact ⟨0, act_zero _⟩
    maps := by
      intro i M x _
      rcases ha i with h | h
      · rw [h, zero_act]
        exact ⟨0, act_zero _⟩
      rw [h]
      exact ⟨x, rfl⟩ }
  refine (D.value_le _ b).trans_eq ?_
  simp only [Bound.cost, b, length_top, sub_self, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun v _ => rank_ofMatrix _ _

theorem value_matching (hc : ∀ i ∈ s, D.Compatible i) (hs : Set.InjOn D.source s)
    (ht : Set.InjOn D.target s) (he : ∀ e, A.map (D.edge e) = 0)
    (hv : ∀ v, A.map (D.vertex v) = 0) (ha : ∀ j ∉ s, A.map (D.arrow j) = 0) :
    D.value A = ∑ i ∈ s, (D.vertexRank (D.target i)).rankOf (A.map (D.arrow i)) := by
  classical
  let B (v : D.V) : Matrix μ κ (D.T v) :=
    if h : ∃ i ∈ s, D.target i = v then
      h.choose_spec.2 ▸ A.map (D.arrow h.choose)
    else 0
  have hb (i : D.I) (hi : i ∈ s) : B (D.target i) = A.map (D.arrow i) := by
    have h : ∃ j ∈ s, D.target j = D.target i := ⟨i, hi, rfl⟩
    unfold B
    rw [dite_eq_left h]
    have hj := ht h.choose_spec.1 hi h.choose_spec.2
    generalize h.choose_spec.2 = e
    generalize h.choose = j at hj e ⊢
    subst j
    rfl
  refine le_antisymm ?_ (D.matching_le A s hc hs ht)
  refine (D.value_le_of_rows A he hv B fun i => ?_).trans_eq ?_
  · by_cases hi : i ∈ s
    · exact Or.inr (hb i hi).symm
    exact Or.inl (ha i hi)
  rw [← Finset.sum_subset (Finset.subset_univ (s.image D.target)) (f := fun v =>
    (D.vertexRank v).rankOf (B v)) (by
      intro v _ h
      rw [show B v = 0 from dite_eq_right (mt Finset.mem_image.mpr h)]
      simp [SylvesterRank.rankOf, SylvesterRank.rank_zero]), Finset.sum_image ht]
  exact Finset.sum_congr rfl fun i hi => by rw [hb i hi]

theorem value_arrow (i : D.I) (hc : D.Compatible i) (he : ∀ e, A.map (D.edge e) = 0)
    (hv : ∀ v, A.map (D.vertex v) = 0) (ha : ∀ j, j ≠ i → A.map (D.arrow j) = 0) :
    D.value A = (D.vertexRank (D.target i)).rankOf (A.map (D.arrow i)) := by
  classical
  rw [D.value_matching A {i} (by simpa using hc)
    (by rw [Finset.coe_singleton]; exact Set.injOn_singleton _ i)
    (by rw [Finset.coe_singleton]; exact Set.injOn_singleton _ i) he hv
    (by simpa using ha), Finset.sum_singleton]

end B0194.TriangularSystem
