module

public import B0192.GraphRing.HNNRetraction
public import Mathlib.GroupTheory.SemidirectProduct

public section

namespace B0192

universe u

variable {A G D : Type u} [Group A] [Group G] [Group D]

theorem isLocallyIndicable_semidirectProduct (φ : G →* MulAut D)
    (hd : IsLocallyIndicable D) (hg : IsLocallyIndicable G) :
    IsLocallyIndicable (SemidirectProduct D G φ) := by
  apply isLocallyIndicable_of_ker SemidirectProduct.rightHom _ hg
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom]
  let e := MonoidHom.ofInjective
    (show Function.Injective (SemidirectProduct.inl : D →* SemidirectProduct D G φ)
      from SemidirectProduct.inl_injective)
  exact isLocallyIndicable_of_injective e.symm.toMonoidHom e.symm.injective hd

namespace IsHNN

open SemidirectProduct

variable {l : A →* G} {t : G} {R : A → A → Prop} (h : IsHNN l t R)

include h

theorem locallyIndicable_of_automorphism (i : A →* D) (hi : Function.Injective i)
    (hd : IsLocallyIndicable D) (σ : MulAut D) (he : ∀ a b, R a b → i a = σ (i b)) :
    Function.Injective l ∧ IsLocallyIndicable G := by
  let F := FreeGroup (ULift.{u} Unit)
  let s : F := FreeGroup.of (ULift.up ())
  let φ : F →* MulAut D := FreeGroup.lift fun _ => σ
  have hs : φ s = σ := FreeGroup.lift_apply_of
  let H := SemidirectProduct D F φ
  let j : A →* H := inl.comp i
  have hj : Function.Injective j := inl_injective.comp hi
  have hr (a b) (hab : R a b) : j a * inr s = inr s * j b := by
    change (inl (i a) : H) * inr s = inr s * inl (i b)
    rw [he a b hab, ← hs, inl_aut, map_inv, inv_mul_cancel_right]
  obtain ⟨q, hq, _⟩ := h.lift H j (inr s) hr
  have hq' : Function.Injective (q.comp l) := by
    intro x y heq
    exact hj ((hq x).symm.trans (heq.trans (hq y)))
  have hf : IsLocallyIndicable F :=
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv
      (isHereditarilyHughesFreeEmbeddable_freeGroup _ ⊤)).1
  exact ⟨fun _ _ h => hq' (congrArg q h),
    h.locallyIndicable_of_injective q hq' (isLocallyIndicable_semidirectProduct φ hd hf)⟩

theorem hereditarily_embeddable_of_automorphism (ha : IsHereditarilyHughesFreeEmbeddable A)
    (σ : MulAut A) (he : ∀ a b, R a b → a = σ b) : IsHereditarilyHughesFreeEmbeddable G := by
  have hd := (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (ha ⊤)).1
  obtain ⟨hi, hg⟩ := h.locallyIndicable_of_automorphism (MonoidHom.id A)
    (fun _ _ h => h) hd σ he
  exact h.hereditarily_embeddable hi ha hg

end IsHNN

end B0192
