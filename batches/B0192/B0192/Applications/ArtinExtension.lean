module

public import B0192.GraphRing.ArtinGroup
public import B0192.Propositions

public section

namespace B0192

open B0096

universe u v

theorem artinExtension : ArtinExtension.{u} := by
  intro V ι Γ F a
  apply hereditarily_embeddable_artin_extension _ _ F a
  rintro r ⟨i, j, _, h⟩
  exact ⟨i, j, h⟩

theorem hereditarily_embeddable_ulift_artin {V : Type} (Γ : SimpleGraph V) :
    IsHereditarilyHughesFreeEmbeddable (ULift.{v} (RightAngledArtinGroup Γ)) := by
  let A := RightAngledArtinGroup Γ
  let e : A ≃* ULift.{v} A := MulEquiv.ulift.symm
  let g : ULift.{v} V → ULift.{v} A := fun i => e (PresentedGroup.of i.down)
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    have hr : Set.range g = e.toMonoidHom '' Set.range (PresentedGroup.of : V → A) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, ⟨i.down, rfl⟩, rfl⟩
      rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨⟨i⟩, rfl⟩
    rw [hr, ← MonoidHom.map_closure, PresentedGroup.closure_range_of,
      Subgroup.map_top_of_surjective _ e.surjective]
  apply hereditarily_embeddable_of_commutation_relations g _ hg
  intro D _ f hf
  let a : V → D := fun i => f ⟨i⟩
  have he (r) (hr : r ∈ commutatorRelators Γ) : FreeGroup.lift a r = 1 := by
    obtain ⟨i, j, _, rfl⟩ := show ∃ i j, Γ.Adj i j ∧ r =
      FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ from hr
    have hu := PresentedGroup.one_of_mem hr
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
      mul_inv_eq_iff_eq_mul] at hu
    have h : Commute (PresentedGroup.of i : A) (PresentedGroup.of j) := hu
    have hv : Commute (a i) (a j) := hf ⟨i⟩ ⟨j⟩ (h.map e)
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hv.eq, mul_inv_cancel_right,
      mul_inv_cancel]
  exact ⟨(PresentedGroup.toGroup he).comp e.symm.toMonoidHom,
    fun i => PresentedGroup.toGroup.of he (x := i.down)⟩

theorem hereditarily_embeddable_ulift_extension {A G D : Type} [Group A] [Group G] [Group D]
    (i : A →* G) (q : G →* D) (hi : Function.Injective i) (he : i.range = q.ker)
    (ha : IsHereditarilyHughesFreeEmbeddable (ULift.{v} A))
    (hd : IsHereditarilyHughesFreeEmbeddable (ULift.{v} D)) :
    IsHereditarilyHughesFreeEmbeddable (ULift.{v} G) := by
  let e : ULift.{v} G ≃* G := MulEquiv.ulift
  let a : ULift.{v} A ≃* A := MulEquiv.ulift
  let d : ULift.{v} D ≃* D := MulEquiv.ulift
  let p := d.symm.toMonoidHom.comp (q.comp e.toMonoidHom)
  let f := e.symm.toMonoidHom.comp (i.comp a.toMonoidHom)
  have hf : Function.Injective f := e.symm.injective.comp (hi.comp a.injective)
  have hk : f.range = p.ker := by
    ext x
    have h : x ∈ p.ker ↔ e x ∈ i.range := by
      rw [he, MonoidHom.mem_ker, MonoidHom.mem_ker]
      exact d.symm.map_eq_one_iff
    rw [h]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨a y, rfl⟩
    rintro ⟨y, hy⟩
    exact ⟨a.symm y, e.injective hy⟩
  apply isHereditarilyHughesFreeEmbeddable_of_ker p _ hd
  rw [← hk]
  exact isHereditarilyHughesFreeEmbeddable_of_mulEquiv (MonoidHom.ofInjective hf) ha

theorem hereditarily_embeddable_ulift_artin_extension {V ι : Type} (Γ : SimpleGraph V)
    (F : Subgroup (FreeGroup ι)) (a : F →* MulAut (RightAngledArtinGroup Γ)) :
    IsHereditarilyHughesFreeEmbeddable
      (ULift.{v} (SemidirectProduct (RightAngledArtinGroup Γ) F a)) := by
  apply hereditarily_embeddable_ulift_extension SemidirectProduct.inl
    SemidirectProduct.rightHom SemidirectProduct.inl_injective
    SemidirectProduct.range_inl_eq_ker_rightHom (hereditarily_embeddable_ulift_artin Γ)
  let e : ULift.{v} F ≃* F := MulEquiv.ulift
  let f : ι → ULift.{v} ι := ULift.up
  have hf : Function.Injective f := fun _ _ h => congrArg ULift.down h
  exact isHereditarilyHughesFreeEmbeddable_of_injective
    ((FreeGroup.map f).comp (F.subtype.comp e.toMonoidHom))
    ((FreeGroup.map_injective hf).comp (F.subtype_injective.comp e.injective))
    (isHereditarilyHughesFreeEmbeddable_freeGroup _)

end B0192
