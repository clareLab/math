module

public import B0178.Flock.Potential
public import Mathlib.Combinatorics.Matroid.Map

@[expose] public section

open B0178

namespace B0181

variable {α β K : Type} [Field K] (e : α ≃ β)

theorem bijective_restrictTo_funCongrLeft (W : Submodule K (β → K)) (B : Set α) :
    Function.Bijective (restrictTo (W.map (LinearEquiv.funCongrLeft K K e).toLinearMap) B) ↔
      Function.Bijective (restrictTo W (e '' B)) := by
  let L := (LinearEquiv.funCongrLeft K K e).submoduleMap W
  let E := LinearEquiv.funCongrLeft K K (e.image B)
  let f := restrictTo (W.map (LinearEquiv.funCongrLeft K K e).toLinearMap) B
  let g := restrictTo W (e '' B)
  have he (w : W) : f (L w) = E (g w) := rfl
  change Function.Bijective f ↔ Function.Bijective g
  constructor
  · intro h
    have hg : g = E.symm ∘ f ∘ L := by
      funext w
      simp only [Function.comp_apply, he, LinearEquiv.symm_apply_apply]
    rw [hg]
    exact E.symm.bijective.comp (h.comp L.bijective)
  · intro h
    have hf : f = E ∘ g ∘ L.symm := by
      funext w
      simp only [Function.comp_apply, ← he, LinearEquiv.apply_symm_apply]
    rw [hf]
    exact E.bijective.comp (h.comp L.symm.bijective)

variable [DecidableEq α] [DecidableEq β]
  {V : (β → ℤ) → Submodule K (β → K)} {r : ℕ}

theorem IsFlock.relabel (hV : IsFlock K r V) :
    IsFlock K r fun a => (V (a ∘ e.symm)).map (LinearEquiv.funCongrLeft K K e).toLinearMap := by
  let L := LinearEquiv.funCongrLeft K K e
  constructor
  · intro a
    exact (L.submoduleMap (V (a ∘ e.symm))).finrank_eq.symm.trans (hV.1 _)
  intro a i
  have he : (a + Pi.single i 1) ∘ e.symm = a ∘ e.symm + Pi.single (e i) 1 := by
    funext j
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  have hz (w : β → K) : zeroAt K i (L w) = L (zeroAt K (e i) w) := by
    funext j
    change zeroAt K i (L w) j = zeroAt K (e i) w (e j)
    simp only [zeroAt_apply, e.injective.eq_iff, show L w j = w (e j) from rfl]
  simp only [he]
  ext w
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hw⟩
    have h : u ∈ V (a ∘ e.symm) ⊓ LinearMap.ker (LinearMap.proj (e i)) := ⟨hu, hw⟩
    rw [hV.2] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨L v, ⟨v, hv, rfl⟩, hz v⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h : zeroAt K (e i) v ∈ V (a ∘ e.symm) ⊓ LinearMap.ker (LinearMap.proj (e i)) := by
      rw [hV.2]
      exact ⟨v, hv, rfl⟩
    change zeroAt K i (L v) ∈ _
    rw [hz]
    exact ⟨⟨_, h.1, rfl⟩, h.2⟩

omit [DecidableEq α] [DecidableEq β] in
theorem isBase_iff_exists_relabel {N : Matroid α}
    (hN : ∀ B : Set β, (N.mapEquiv e).IsBase B ↔
      ∃ a, Function.Bijective (restrictTo (V a) B)) (B : Set α) :
    N.IsBase B ↔ ∃ a : α → ℤ, Function.Bijective
      (restrictTo ((V (a ∘ e.symm)).map (LinearEquiv.funCongrLeft K K e).toLinearMap) B) := by
  simp only [bijective_restrictTo_funCongrLeft]
  have h := hN (e '' B)
  rw [Matroid.mapEquiv_isBase_iff, Equiv.symm_image_image] at h
  rw [h]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b ∘ e, by rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, ha⟩

end B0181
