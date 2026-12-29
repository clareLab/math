module

public import B0190.Pictures.Cancellation

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

theorem reduces_four {Δ : Diagram P G a b} {Γ : Diagram P G b c}
    {Θ : Diagram P G c b} {Λ : Diagram P G b d}
    (h : (Γ.comp Θ).Reduces (identity P G b)) :
    ((Δ.comp Γ).comp (Θ.comp Λ)).Reduces (Δ.comp Λ) := by
  refine Reduces.trans (.iso (comp_assoc _ _ _)) (Reduces.comp_left ?_ Δ)
  refine Reduces.trans (.iso (comp_assoc _ _ _).symm) ?_
  exact (h.comp_right Λ).trans (.iso (identity_comp Λ))

def HasInverse (P : Presentation α) (G : α → Type*) [∀ x, Group (G x)]
    (g : Geometry) (a b : List α) : Prop :=
  ∃ (Δ : Diagram P G a b) (Γ : Diagram P G b a), Δ.Readable g ∧ Γ.Readable g ∧
    (Δ.comp Γ).Reduces (identity P G a) ∧ (Γ.comp Δ).Reduces (identity P G b)

variable {g : Geometry}

theorem HasInverse.trans (h : HasInverse P G g a b) (k : HasInverse P G g b c) :
    HasInverse P G g a c := by
  obtain ⟨Δ, Γ, hΔ, hΓ, hl, hr⟩ := h
  obtain ⟨Θ, Λ, hΘ, hΛ, hk, hk'⟩ := k
  exact ⟨_, _, hΔ.comp hΘ, hΛ.comp hΓ, (reduces_four hk).trans hl,
    (reduces_four hr).trans hk'⟩

theorem hasInverse_of_rearranges (P : Presentation α) (G : α → Type*) [∀ x, Group (G x)]
    (h : g.Rearranges a b) : HasInverse P G g a b := by
  obtain ⟨e, σ, he, hσ, hg⟩ := h.exists_equiv
  obtain ⟨τ, hτ, hg'⟩ := inverse_allowed e σ hσ hg
  have he' (i) : a.get (e.symm i) = b.get i := by rw [← he, Equiv.apply_symm_apply]
  exact ⟨_, _, readable_permutation P G e he 1 σ hσ hg,
    readable_permutation P G e.symm he' 1 τ hτ hg',
    .iso (permutation_comp_symm e.symm he' he), .iso (permutation_comp_symm e he he')⟩

theorem exists_inverse_elementary (P : Presentation α) (G : α → Type*) [∀ x, Group (G x)]
    (x y : List α) (r : P.Name × Bool) :
    ∃ Γ : Diagram P G (x ++ P.output r ++ y) (x ++ P.input r ++ y), Γ.Readable g ∧
      ((elementary x y P G r).comp Γ).Reduces (identity P G (x ++ P.input r ++ y)) ∧
      (Γ.comp (elementary x y P G r)).Reduces (identity P G (x ++ P.output r ++ y)) := by
  have hh (q : P.Name × Bool) (u v : Fin (elementary x y P G q).cells → Colours G)
      (s t : Colours G) (h : (elementary x y P G q).Incidence u v s t)
      (j : Fin (elementary x y P G q).cells) :
      (∀ i < x.length, s i = t i) ∧
      (∀ i < (P.input q).length, s (x.length + i) = v j i) ∧
      (∀ i < (P.output q).length, u j i = t (x.length + i)) ∧
      (∀ i < y.length, s (x.length + (P.input q).length + i) =
        t (x.length + (P.output q).length + i)) := by
    have he : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst j
    exact incidence_elementary P G x y q h
  obtain ⟨r, _ | _⟩ := r
  · exact ⟨_,
      .elementary _ (isElementary_elementary x y P G (r, true)),
      .delete (elementary_cancellation P G x y (r, false) (r, true) rfl rfl rfl
        (elementary x y P G (r, true)) rfl (fun _ => rfl) (hh _)),
      .delete (elementary_cancellation P G x y (r, true) (r, false) rfl rfl rfl
        (elementary x y P G (r, false)) rfl (fun _ => rfl) (hh _))⟩
  · exact ⟨_,
      .elementary _ (isElementary_elementary x y P G (r, false)),
      .delete (elementary_cancellation P G x y (r, true) (r, false) rfl rfl rfl
        (elementary x y P G (r, false)) rfl (fun _ => rfl) (hh _)),
      .delete (elementary_cancellation P G x y (r, false) (r, true) rfl rfl rfl
        (elementary x y P G (r, true)) rfl (fun _ => rfl) (hh _))⟩

theorem hasInverse_step (P : Presentation α) (G : α → Type*) [∀ x, Group (G x)]
    (x y : List α) (r : P.Name × Bool) :
    HasInverse P G g (x ++ P.input r ++ y) (x ++ P.output r ++ y) := by
  obtain ⟨Γ, hΓ, hl, hr⟩ := exists_inverse_elementary (g := g) P G x y r
  exact ⟨_, Γ, .elementary _ (isElementary_elementary x y P G r), hΓ, hl, hr⟩

theorem hasInverse_of_reachable (G : α → Type*) [∀ x, Group (G x)] (h : ReachableWord P g a b) :
    HasInverse P G g a b := by
  induction h with
  | refl =>
    have hi : (identity P G a).Readable g := readable_straight G a 1
    exact ⟨_, _, hi, hi, .iso (identity_comp _), .iso (identity_comp _)⟩
  | step x y r _ ih => exact ih.trans (hasInverse_step P G x y r)
  | rearrange _ h ih => exact ih.trans (hasInverse_of_rearranges P G h)

end Diagram

end

end B0190.Statements
