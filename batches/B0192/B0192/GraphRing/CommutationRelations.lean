module

public import B0192.Tree.AdjoinGenerator
public import B0192.GraphRing.HNNRetraction
public import B0192.CrossedProduct.ExtensionClosure

public section

namespace B0192

universe u

variable {ι G : Type u} [Group G] (g : ι → G)
  (hl : ∀ (D : Type u) [Group D] (f : ι → D),
    (∀ i j, Commute (g i) (g j) → Commute (f i) (f j)) → ∃ q : G →* D, ∀ i, q (g i) = f i)

include hl

theorem hereditarily_embeddable_insert (s : Set ι) (t : ι) (ht : t ∉ s)
    (hs : IsHereditarilyHughesFreeEmbeddable (Subgroup.closure (g '' s))) :
    IsHereditarilyHughesFreeEmbeddable (Subgroup.closure (g '' insert t s)) := by
  classical
  let A := Subgroup.closure (g '' s)
  let B := Subgroup.closure (g '' insert t s)
  have hab : A ≤ B := Subgroup.closure_mono (Set.image_mono (Set.subset_insert t s))
  have ha (i) (hi : i ∈ s) : g i ∈ A := Subgroup.subset_closure ⟨i, hi, rfl⟩
  have hb : g t ∈ B := Subgroup.subset_closure ⟨t, Set.mem_insert _ _, rfl⟩
  let R (x y : A) := x = y ∧ Commute x.val (g t)
  suffices IsHNN (Subgroup.inclusion hab) ⟨g t, hb⟩ R from
    this.hereditarily_embeddable_of_centralizer (fun _ _ h => h.1) hs
  constructor
  · rintro a _ ⟨rfl, h⟩
    exact Subtype.ext h.eq
  · exact adjoin_generator_induction g s t A B hab ha hb rfl
  intro D _ p u hu
  let f (i) := if h : i ∈ s then p ⟨g i, ha i h⟩ else if i = t then u else 1
  have hf (i j) (he : Commute (g i) (g j)) : Commute (f i) (f j) := by
    by_cases hi : i ∈ s
    · rw [show f i = p ⟨g i, ha i hi⟩ from dite_eq_left hi]
      by_cases hj : j ∈ s
      · rw [show f j = p ⟨g j, ha j hj⟩ from dite_eq_left hj]
        have hh : Commute (⟨g i, ha i hi⟩ : A) ⟨g j, ha j hj⟩ := Subtype.ext he.eq
        exact hh.map p
      by_cases hj' : j = t
      · subst j
        rw [show f t = u by simp [f, ht]]
        exact hu _ _ ⟨rfl, he⟩
      rw [show f j = 1 by simp [f, hj, hj']]
      exact Commute.one_right _
    by_cases hi' : i = t
    · subst i
      rw [show f t = u by simp [f, ht]]
      by_cases hj : j ∈ s
      · rw [show f j = p ⟨g j, ha j hj⟩ from dite_eq_left hj]
        exact (hu _ _ ⟨rfl, he.symm⟩).symm
      by_cases hj' : j = t
      · subst j
        rw [show f t = u by simp [f, ht]]
      rw [show f j = 1 by simp [f, hj, hj']]
      exact Commute.one_right _
    rw [show f i = 1 by simp [f, hi, hi']]
    exact Commute.one_left _
  obtain ⟨q, hq⟩ := hl D f hf
  refine ⟨q.comp B.subtype, hom_eq_on_generated_subgroup g s p q ?_, ?_⟩
  · intro i hi
    rw [hq]
    exact dite_eq_left hi
  change q (g t) = u
  simp [hq, f, ht]

theorem hereditarily_embeddable_of_commutation_relations
    (hg : Subgroup.closure (Set.range g) = ⊤) : IsHereditarilyHughesFreeEmbeddable G := by
  classical
  let A (s : Finset ι) := Subgroup.closure (g '' (s : Set ι))
  have hd : Directed (· ≤ ·) A := fun s t => ⟨s ∪ t,
    Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)),
    Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right))⟩
  have ht : (⨆ s, A s) = ⊤ := by
    apply top_unique
    rw [← hg, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact le_iSup A {i} (Subgroup.subset_closure ⟨i, by simp, rfl⟩)
  apply (directedUnionClosure _ _ A hd ht).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he : A ∅ = ⊥ := by simp [A]
    rw [he]
    intro L
    exact (isLewin_of_subsingleton L).isHughesFreeEmbeddable
  | @insert t s ht ih =>
    unfold A
    rw [Finset.coe_insert]
    exact hereditarily_embeddable_insert g hl s t ht ih

end B0192
