module

public import B0190.Pictures.BaseChange
public import B0190.Pictures.Separation
public import B0190.Statements.Criteria
public import B0190.Groups.Subgroups

@[expose] public section

namespace B0190

noncomputable section

open Statements

variable {α : Type*} (G : α → Type*) [∀ x, Group (G x)]
  (b : List α) (i : Fin b.length)

def labelAt : G (b.get i) →* (∀ j, G (b.get j)) where
  toFun g := Function.update 1 i g
  map_one' := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  map_mul' g h := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]

theorem labelAt_injective : Function.Injective (labelAt G b i) := by
  intro g h he
  simpa [labelAt] using congrFun he i

theorem pictureBaseChange : PictureBaseChange := by
  intro α P G _ g a b hn hr
  obtain ⟨Δ, Γ, hΔ, hΓ, hl, hk⟩ := Diagram.hasInverse_of_reachable G hr
  let E : DiagramGroup P G b ≃* DiagramGroup P G a :=
    { toFun := Diagram.changeBaseHom Δ Γ hn hk
      invFun := Diagram.changeBaseHom Γ Δ hn hl
      left_inv := fun x => DFunLike.congr_fun (Diagram.changeBaseHom_comp Γ Δ hn hl hk) x
      right_inv := fun x => DFunLike.congr_fun (Diagram.changeBaseHom_comp Δ Γ hn hk hl) x
      map_mul' := map_mul (Diagram.changeBaseHom Δ Γ hn hk) }
  let e := Diagram.pictureEquiv Δ Γ hn hk hl hΔ hΓ
  let f := e.toMonoidHom.comp (Diagram.straightHom P G b g)
  have hf : Function.Injective f :=
    e.injective.comp (Diagram.Interpretation.straightHom_injective P G hn b g)
  refine ⟨⟨E, e, fun _ => rfl, hf⟩, ⟨f, hf⟩, ?_⟩
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  let ι := f.comp (labelAt G b i)
  have hi : Function.Injective ι := hf.comp (labelAt_injective G b i)
  exact ⟨isSofic_of_injective ι hi, fun _ _ => isLinearSofic_of_injective ι hi⟩

end

end B0190
