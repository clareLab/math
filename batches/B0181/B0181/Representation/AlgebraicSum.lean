module

public import B0178.Representation.LinearForms
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Sum

@[expose] public section

noncomputable section

open B0178

namespace B0181

theorem algebraicIndepOn_image_iff {ι ι' K A : Type} [Field K] [CommRing A] [Algebra K A]
    {f : ι → ι'} (hf : Function.Injective f) (v : ι' → A) (s : Set ι) :
    AlgebraicIndepOn K v (f '' s) ↔ AlgebraicIndepOn K (v ∘ f) s :=
  ⟨fun h => h.comp (fun i : s => (⟨f i, Set.mem_image_of_mem f i.2⟩ : f '' s))
      fun _ _ hab => Subtype.ext (hf (congrArg Subtype.val hab)),
    fun h => h.image_of_comp s f v⟩

theorem algebraicCharacteristicSet_mapEquiv {α β : Type} (M : Matroid α) (e : α ≃ β) :
    algebraicCharacteristicSet (M.mapEquiv e) = algebraicCharacteristicSet M := by
  ext c
  constructor
  · rintro ⟨K, _, rfl, H, _, _, x, hx⟩
    refine ⟨K, inferInstance, rfl, H, inferInstance, inferInstance, x ∘ e, fun I => ?_⟩
    have h1 := hx (e '' I)
    rw [Matroid.mapEquiv_indep_iff, Equiv.symm_image_image] at h1
    rw [h1]
    exact algebraicIndepOn_image_iff e.injective x I
  · rintro ⟨K, _, rfl, H, _, _, x, hx⟩
    refine ⟨K, inferInstance, rfl, H, inferInstance, inferInstance, x ∘ e.symm, fun I => ?_⟩
    rw [Matroid.mapEquiv_indep_iff, hx]
    exact algebraicIndepOn_image_iff e.symm.injective x I

theorem algebraicCharacteristicSet_sum_subset {α β : Type} (M : Matroid α) (N : Matroid β) :
    algebraicCharacteristicSet (M.sum N) ⊆
      algebraicCharacteristicSet M ∩ algebraicCharacteristicSet N := by
  rintro c ⟨K, _, rfl, H, _, _, x, hx⟩
  refine ⟨⟨K, inferInstance, rfl, H, inferInstance, inferInstance, x ∘ Sum.inl, fun I => ?_⟩,
    ⟨K, inferInstance, rfl, H, inferInstance, inferInstance, x ∘ Sum.inr, fun I => ?_⟩⟩
  · have h1 := hx (Sum.inl '' I)
    rw [Matroid.sum_indep_iff, Set.preimage_image_eq _ Sum.inl_injective,
      Set.preimage_inr_image_inl] at h1
    have h2 := algebraicIndepOn_image_iff (K := K) Sum.inl_injective x I
    exact ⟨fun h => h2.1 (h1.1 ⟨h, N.empty_indep⟩), fun h => (h1.2 (h2.2 h)).1⟩
  · have h1 := hx (Sum.inr '' I)
    rw [Matroid.sum_indep_iff, Set.preimage_image_eq _ Sum.inr_injective,
      Set.preimage_inl_image_inr] at h1
    have h2 := algebraicIndepOn_image_iff (K := K) Sum.inr_injective x I
    exact ⟨fun h => h2.1 (h1.1 ⟨M.empty_indep, h⟩), fun h => (h1.2 (h2.2 h)).2⟩

end B0181
