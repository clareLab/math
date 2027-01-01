module

public import B0194.Lemmas

@[expose] public noncomputable section

namespace B0194

open Module Submodule
open scoped Classical

variable {D E κ : Type*} [DivisionRing D] [DivisionRing E] [Fintype κ]

theorem exists_separating_coordinates (V : Submodule D (κ → D)) :
    ∃ T : Finset κ, T.card ≤ finrank D V ∧
      ∀ v ∈ V, (∀ i ∈ T, v i = 0) → v = 0 := by
  let L := Finset.univ.filter fun T : Finset κ => ∀ v ∈ V, (∀ i ∈ T, v i = 0) → v = 0
  have hn : L.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun v _ hv => funext fun i => hv i (Finset.mem_univ _)⟩⟩
  obtain ⟨T, ht, hm⟩ := Finset.exists_min_image L Finset.card hn
  have hs := (Finset.mem_filter.mp ht).2
  refine ⟨T, ?_, hs⟩
  have hex (i : T) : ∃ v ∈ V, v i ≠ 0 ∧ ∀ j : T, j ≠ i → v j = 0 := by
    have h : ¬∀ v ∈ V, (∀ j ∈ T.erase i.val, v j = 0) → v = 0 := by
      intro he
      exact (Finset.card_erase_lt_of_mem i.property).not_ge
        (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    push Not at h
    obtain ⟨v, hv, hz, hne⟩ := h
    refine ⟨v, hv, fun hi => hne (hs v hv ?_), fun j hj =>
      hz _ (Finset.mem_erase.mpr ⟨fun h => hj (Subtype.ext h), j.property⟩)⟩
    intro j hj
    by_cases h : j = i.val
    · rwa [h]
    · exact hz _ (Finset.mem_erase.mpr ⟨h, hj⟩)
  choose v hv hn hz using hex
  have hi : LinearIndependent D v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have he := congrFun hc (i.val)
    rw [Finset.sum_apply, Finset.sum_eq_single i] at he
    · exact (mul_eq_zero.mp he).resolve_right (hn i)
    · intro j _ hj
      simp [hz j i (Ne.symm hj)]
    · simp
  have hle : span D (Set.range v) ≤ V := span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hv i)
  simpa only [finrank_span_eq_card hi, Fintype.card_coe] using Submodule.finrank_mono hle

theorem finrank_le_of_separating_coordinates {U : Type*} [Fintype U]
    (V : Submodule E (κ × U → E)) (T : Finset κ)
    (hs : ∀ v ∈ V, (∀ i ∈ T, ∀ j, v (i, j) = 0) → v = 0) :
    finrank E V ≤ T.card * Fintype.card U := by
  let L : V →ₗ[E] (T × U → E) :=
    { toFun := fun v p => v.val (p.1.val, p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hv => Subtype.ext (hs v v.property ?_)
    exact fun i hi j => congrFun hv (⟨i, hi⟩, j)
  simpa only [Module.finrank_pi, Fintype.card_prod, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hi

end B0194
