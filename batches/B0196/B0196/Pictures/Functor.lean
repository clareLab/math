module

public import B0196.Pictures.Heterogeneous
public import B0190.Pictures.BaseChange

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P P' : Presentation α} {G : α → Type*} [∀ s, Group (G s)]
  {a b : List α}

theorem lift_functor_eq_one (hn : ∀ r, P'.lhs r ≠ [] ∧ P'.rhs r ≠ [])
    (F : Diagram P G a a → Diagram P' G b b)
    (hr : ∀ Δ Γ, Δ.Reduces Γ → (F Δ).Reduces (F Γ))
    (hc : ∀ Δ Γ Θ, Δ.IsComposite Γ Θ → ((F Δ).comp (F Γ)).Reduces (F Θ))
    (w : FreeGroup (Diagram P G a a)) (hw : w ∈ diagramRelations P G a) :
    FreeGroup.lift (fun Δ => (PresentedGroup.of (F Δ) : DiagramGroup P' G b)) w = 1 := by
  rcases hw with ⟨L, K, hLK, rfl⟩ | ⟨L, K, T, ht, rfl⟩
  · have hh : L.Reduces K :=
      hLK.elim (fun h => .iso h.equivalent) (fun h => .delete h.contracts)
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, (hr _ _ hh).of_eq hn, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, (isComposite_comp _ _).of_mul,
      (hc _ _ _ ht).of_eq hn, mul_inv_cancel]

def functorHom (hn : ∀ r, P'.lhs r ≠ [] ∧ P'.rhs r ≠ [])
    (F : Diagram P G a a → Diagram P' G b b)
    (hr : ∀ Δ Γ, Δ.Reduces Γ → (F Δ).Reduces (F Γ))
    (hc : ∀ Δ Γ Θ, Δ.IsComposite Γ Θ → ((F Δ).comp (F Γ)).Reduces (F Θ)) :
    DiagramGroup P G a →* DiagramGroup P' G b :=
  PresentedGroup.toGroup (f := fun Δ => PresentedGroup.of (F Δ))
    (lift_functor_eq_one hn F hr hc)

theorem functorHom_of (hn : ∀ r, P'.lhs r ≠ [] ∧ P'.rhs r ≠ [])
    (F : Diagram P G a a → Diagram P' G b b)
    (hr : ∀ Δ Γ, Δ.Reduces Γ → (F Δ).Reduces (F Γ))
    (hc : ∀ Δ Γ Θ, Δ.IsComposite Γ Θ → ((F Δ).comp (F Γ)).Reduces (F Θ))
    (Δ : Diagram P G a a) :
    functorHom hn F hr hc (PresentedGroup.of Δ) = PresentedGroup.of (F Δ) :=
  PresentedGroup.toGroup.of _

theorem diagramGroup_hom_ext {H : Type*} [Group H] {f g : DiagramGroup P G a →* H}
    (h : ∀ Δ : Diagram P G a a, f (PresentedGroup.of Δ) = g (PresentedGroup.of Δ)) : f = g :=
  PresentedGroup.ext h

theorem functorHom_mapsTo (hn : ∀ r, P'.lhs r ≠ [] ∧ P'.rhs r ≠ [])
    (F : Diagram P G a a → Diagram P' G b b)
    (hr : ∀ Δ Γ, Δ.Reduces Γ → (F Δ).Reduces (F Γ))
    (hc : ∀ Δ Γ Θ, Δ.IsComposite Γ Θ → ((F Δ).comp (F Γ)).Reduces (F Θ)) {g : Geometry}
    (hp : ∀ Δ, Δ.Readable g → ∃ Λ : Diagram P' G b b, Λ.Readable g ∧ (F Δ).Reduces Λ) :
    (pictureProduct P G g a).map (functorHom hn F hr hc) ≤ pictureProduct P' G g b := by
  rw [pictureProduct, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_, ⟨Δ, hΔ, rfl⟩, rfl⟩
  obtain ⟨Λ, hΛ, hr'⟩ := hp Δ hΔ
  rw [functorHom_of, hr'.of_eq hn]
  exact Subgroup.subset_closure ⟨Λ, hΛ, rfl⟩

end

end B0196
