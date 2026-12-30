module

public import B0190.Pictures.Contraction
public import B0190.Pictures.Associativity

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

theorem extend_injection {A B C D E : Type*} (e : A → B) (i j : B) (he : Function.Injective e)
    (hr : ∀ b, (b ≠ i ∧ b ≠ j) ↔ b ∈ Set.range e) (l : A ⊕ C ≃ D) (r : B ⊕ C ≃ E) :
    ∃ k : D → E, Function.Injective k ∧
      (∀ b, (b ≠ r (.inl i) ∧ b ≠ r (.inl j)) ↔ b ∈ Set.range k) ∧
      (∀ a, k (l (.inl a)) = r (.inl (e a))) ∧ (∀ c, k (l (.inr c)) = r (.inr c)) := by
  let k := r ∘ Sum.map e (id : C → C) ∘ l.symm
  have hl (a) : k (l (.inl a)) = r (.inl (e a)) := by simp [k]
  have hr' (c) : k (l (.inr c)) = r (.inr c) := by simp [k]
  refine ⟨k, ?_, ?_, hl, hr'⟩
  · intro x y h
    obtain ⟨a | c, rfl⟩ := l.surjective x <;>
      obtain ⟨b | d, rfl⟩ := l.surjective y <;>
      simp [hl, hr', he.eq_iff] at h ⊢ <;> assumption
  intro b
  obtain ⟨b | c, rfl⟩ := r.surjective b
  · simp [hr]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, hl a⟩
    · rintro ⟨x, hx⟩
      obtain ⟨a | c, rfl⟩ := l.surjective x
      · exact ⟨a, Sum.inl.inj (r.injective ((hl a).symm.trans hx))⟩
      · simp [hr'] at hx
  · exact iff_of_true (by simp) ⟨_, hr' c⟩

theorem Contracts.comp_right {Δ Γ : Diagram P G a b} (h : Δ.Contracts Γ)
    (Θ : Diagram P G b c) : (Δ.comp Θ).Contracts (Γ.comp Θ) := by
  obtain ⟨i, j, e, hr, hinj, hrange, he, hw⟩ := h
  obtain ⟨f, fl, fr, fw⟩ := (Δ.isComposite_comp Θ).incidence
  obtain ⟨g, gl, gr, gw⟩ := (Γ.isComposite_comp Θ).incidence
  obtain ⟨k, hk, hr', kl, kr⟩ := extend_injection e i j hinj hrange g f
  refine ⟨f (.inl i), f (.inl j), k, by rw [fl, fl, hr], hk, hr', ?_, ?_⟩
  · intro p
    obtain ⟨p | p, rfl⟩ := g.surjective p
    · rw [kl, fl, he, gl]
    · rw [kr, fr, gr]
  intro u v x y hu
  obtain ⟨z, h₁, h₂⟩ := (fw _ _ _ _).mp hu
  obtain ⟨h₃, h₄⟩ := hw _ _ _ _ h₁
  rw [fl]
  refine ⟨h₃, fun h => (gw _ _ _ _).mpr ⟨z, ?_, ?_⟩⟩
  · simpa only [Function.comp_def, kl] using h₄ h
  · simpa only [Function.comp_def, kr] using h₂

theorem Contracts.comp_left {Δ Γ : Diagram P G b c} (h : Δ.Contracts Γ)
    (Θ : Diagram P G a b) : (Θ.comp Δ).Contracts (Θ.comp Γ) := by
  obtain ⟨i, j, e, hr, hinj, hrange, he, hw⟩ := h
  obtain ⟨f, fl, fr, fw⟩ := (Θ.isComposite_comp Δ).incidence
  obtain ⟨g, gl, gr, gw⟩ := (Θ.isComposite_comp Γ).incidence
  obtain ⟨k, hk, hr', kr, kl⟩ := extend_injection e i j hinj hrange
    ((Equiv.sumComm _ _).trans g) ((Equiv.sumComm _ _).trans f)
  change ∀ a, k (g (.inr a)) = f (.inr (e a)) at kr
  change ∀ a, k (g (.inl a)) = f (.inl a) at kl
  refine ⟨f (.inr i), f (.inr j), k, by rw [fr, fr, hr], hk, hr', ?_, ?_⟩
  · intro p
    obtain ⟨p | p, rfl⟩ := g.surjective p
    · rw [kl, fl, gl]
    · rw [kr, fr, he, gr]
  intro u v x y hu
  obtain ⟨z, h₁, h₂⟩ := (fw _ _ _ _).mp hu
  obtain ⟨h₃, h₄⟩ := hw _ _ _ _ h₂
  rw [fr]
  refine ⟨h₃, fun h => (gw _ _ _ _).mpr ⟨z, ?_, ?_⟩⟩
  · simpa only [Function.comp_def, kl] using h₁
  · simpa only [Function.comp_def, kr] using h₄ h

inductive Reduces : Diagram P G a b → Diagram P G a b → Prop
  | iso {Δ Γ} : Equivalent Δ Γ → Reduces Δ Γ
  | delete {Δ Γ} : Contracts Δ Γ → Reduces Δ Γ
  | trans {Δ Γ Θ} : Reduces Δ Γ → Reduces Γ Θ → Reduces Δ Θ

theorem Reduces.comp_right {Δ Γ : Diagram P G a b} (h : Δ.Reduces Γ)
    (Θ : Diagram P G b c) : (Δ.comp Θ).Reduces (Γ.comp Θ) := by
  induction h with
  | iso h => exact .iso (h.comp (.refl Θ))
  | delete h => exact .delete (h.comp_right Θ)
  | trans _ _ h k => exact h.trans k

theorem Reduces.comp_left {Δ Γ : Diagram P G b c} (h : Δ.Reduces Γ)
    (Θ : Diagram P G a b) : (Θ.comp Δ).Reduces (Θ.comp Γ) := by
  induction h with
  | iso h => exact .iso ((Equivalent.refl Θ).comp h)
  | delete h => exact .delete (h.comp_left Θ)
  | trans _ _ h k => exact h.trans k

theorem Reduces.of_eq {Δ Γ : Diagram P G a a} (h : Δ.Reduces Γ)
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) :
    (PresentedGroup.of Δ : DiagramGroup P G a) = PresentedGroup.of Γ := by
  induction h with
  | iso h => exact of_eq_of_relation (.inl h.isomorphic)
  | delete h => exact of_eq_of_relation (.inr (h.deletion hn))
  | trans _ _ h k => exact h.trans k

end Diagram

end

end B0190.Statements
