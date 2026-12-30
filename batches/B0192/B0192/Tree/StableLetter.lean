module

public import B0192.Tree.HNN

public section

namespace B0192.IsHNN

universe u

variable {A G D : Type u} [Group A] [Group G] [Group D] {l : A →* G} {t : G}
  {R : A → A → Prop} (h : IsHNN l t R)

include h in
theorem hom_ext {f g : G →* D} (hl : ∀ a, f (l a) = g (l a)) (ht : f t = g t) : f = g := by
  apply MonoidHom.ext
  intro x
  induction x using h.induction with
  | _h1 => rw [map_one, map_one]
  | _hl x a ih => rw [map_mul, map_mul, ih, hl]
  | _ht x ih => rw [map_mul, map_mul, ih, ht]
  | _hi x ih => rw [map_mul, map_mul, map_inv, map_inv, ih, ht]

theorem exists_mulEquiv_of_stableLetter (h : IsHNN l t (fun _ _ => False)) (a b : A) :
    ∃ e : G ≃* G, (∀ x, e (l x) = l x) ∧ e t = l a * t * l b := by
  obtain ⟨f, hf, ht⟩ := h.lift G l (l a * t * l b) (by simp)
  obtain ⟨g, hg, hu⟩ := h.lift G l (l a⁻¹ * t * l b⁻¹) (by simp)
  have he : f.comp g = MonoidHom.id _ := by
    refine h.hom_ext (fun x => ?_) ?_
    · rw [MonoidHom.comp_apply, hg, hf, MonoidHom.id_apply]
    rw [MonoidHom.comp_apply, hu, map_mul, map_mul, hf, ht, hf, map_inv, map_inv,
      MonoidHom.id_apply]
    simp [mul_assoc]
  have he' : g.comp f = MonoidHom.id _ := by
    refine h.hom_ext (fun x => ?_) ?_
    · rw [MonoidHom.comp_apply, hf, hg, MonoidHom.id_apply]
    rw [MonoidHom.comp_apply, ht, map_mul, map_mul, hg, hu, hg, map_inv, map_inv,
      MonoidHom.id_apply]
    simp [mul_assoc]
  exact ⟨{ f with invFun := g
                  left_inv := fun x => DFunLike.congr_fun he' x
                  right_inv := fun x => DFunLike.congr_fun he x }, hf, ht⟩

theorem exists_mulEquiv_inv_stableLetter (h : IsHNN l t (fun _ _ => False)) :
    ∃ e : G ≃* G, (∀ x, e (l x) = l x) ∧ e t = t⁻¹ := by
  obtain ⟨f, hf, ht⟩ := h.lift G l t⁻¹ (by simp)
  have he : f.comp f = MonoidHom.id _ := by
    refine h.hom_ext (fun x => ?_) ?_
    · rw [MonoidHom.comp_apply, hf, hf, MonoidHom.id_apply]
    rw [MonoidHom.comp_apply, ht, map_inv, ht, inv_inv, MonoidHom.id_apply]
  exact ⟨{ f with invFun := f
                  left_inv := fun x => DFunLike.congr_fun he x
                  right_inv := fun x => DFunLike.congr_fun he x }, hf, ht⟩

end B0192.IsHNN
