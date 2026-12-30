module

public import B0192.Tree.TranslatedPresentation

public section

namespace B0192

universe u

theorem mem_normalClosure_finite_image {G I : Type*} [Group G] (r : I → G)
    {x : G} (h : x ∈ Subgroup.normalClosure (Set.range r)) :
    ∃ F : Finset I, x ∈ Subgroup.normalClosure (r '' (F : Set I)) := by
  classical
  rw [Subgroup.normalClosure] at h
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨a, rfl⟩ := isConj_iff.mp hc
    refine ⟨{i}, ?_⟩
    simp only [Finset.coe_singleton, Set.image_singleton]
    exact Subgroup.Normal.conj_mem (r i)
      (Subgroup.subset_normalClosure (Set.mem_singleton (r i))) a
  | one => exact ⟨∅, Subgroup.one_mem _⟩
  | inv _ _ ih =>
    obtain ⟨F, hf⟩ := ih
    exact ⟨F, inv_mem hf⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨A, ha⟩ := ih
    obtain ⟨B, hb⟩ := jh
    refine ⟨A ∪ B, mul_mem ?_ ?_⟩
    · exact Subgroup.normalClosure_mono (Set.image_mono
        (show (A : Set I) ⊆ ↑(A ∪ B : Finset I) from fun _ h => Finset.mem_union_left _ h)) ha
    exact Subgroup.normalClosure_mono (Set.image_mono
      (show (B : Set I) ⊆ ↑(A ∪ B : Finset I) from fun _ h => Finset.mem_union_right _ h)) hb

variable {G : Type u} [Group G]

theorem normalClosure_translated_relations (hg : IsLocallyIndicable G)
    (r : G → FreeGroup G) (S : Finset G) (hn : S.Nonempty)
    (hr : ∀ a, r a ∈ letterSubgroup (translatedLetters S a))
    (hf : ∀ a, ∀ x ∈ S, FreeOn {r a} {a * x}ᶜ)
    (a : G) (x : FreeGroup G) (hx : x ∈ letterSubgroup (translatedLetters S a)) :
    x ∈ Subgroup.normalClosure (Set.range r) ↔ x ∈ Subgroup.normalClosure {r a} := by
  classical
  refine ⟨fun h => ?_, fun h => Subgroup.normalClosure_mono
    (Set.singleton_subset_iff.mpr (Set.mem_range_self (f := r) a)) h⟩
  obtain ⟨F, hF⟩ := mem_normalClosure_finite_image r h
  obtain ⟨u, hu⟩ := hn
  have ha := Finset.mem_insert_self a F
  have he := subpresentation_translates hg r S hr hf (insert a F) ⟨a, ha⟩ Set.univ
    (fun _ _ _ _ _ => Iff.rfl) ⟨u, hu, fun _ _ => Set.mem_univ _⟩
  apply he.1 a ha x hx
  exact Subgroup.normalClosure_mono (Set.image_mono
    (show (F : Set G) ⊆ ↑(insert a F) from fun _ h => Finset.mem_insert_of_mem h)) hF

end B0192
