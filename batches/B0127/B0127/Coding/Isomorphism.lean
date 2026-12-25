module

public import B0060.Basic.Defs

@[expose] public section

namespace B0127

open B0060.Statements

universe u

variable {σ : Signature} {Q : Model.{u}} {orac : Bool}

theorem HasGadget.of_equiv {A A' : Struct σ} (e : A.Dom ≃ A'.Dom)
    (he : ∀ R s, s ∈ A.rel R ↔ e ∘ s ∈ A'.rel R) (h : HasGadget Q orac A) :
    HasGadget Q orac A' := by
  obtain ⟨G, x, y, h1, h2⟩ := h
  have he' : ∀ R s, s ∈ A'.rel R ↔ e.symm ∘ s ∈ A.rel R := fun R s => by
    rw [he R]
    simp [Function.comp_def]
  refine ⟨G, x, y, fun a b => ?_, fun 𝒜 _ hQ p hp a b => ?_⟩
  · obtain ⟨𝒜, i, hQ, p, hp, hx, hy⟩ := h1 (e.symm a) (e.symm b)
    exact ⟨𝒜, i, hQ, _, hp.transport_target e he, hx, hy⟩
  · have h3 := h2 𝒜 hQ _ (hp.transport_target e.symm he') (e.symm a) (e.symm b)
    simpa using h3

theorem hasGadget_congr {A A' : Struct σ} (e : A.Dom ≃ A'.Dom)
    (he : ∀ R s, s ∈ A.rel R ↔ e ∘ s ∈ A'.rel R) : HasGadget Q orac A ↔ HasGadget Q orac A' := by
  refine ⟨HasGadget.of_equiv e he, HasGadget.of_equiv e.symm fun R s => ?_⟩
  rw [he R]
  simp [Function.comp_def]

theorem hasGadget_congr_arity {S : Type} [Fintype S] {ar ar' : S → ℕ} (h : ar = ar')
    {A : Struct ⟨S, ar⟩} {A' : Struct ⟨S, ar'⟩} (e : A.Dom ≃ A'.Dom)
    (he : ∀ R (s : Fin (ar R) → A.Dom),
      s ∈ A.rel R ↔ (fun i => e (s (Fin.cast (congrFun h R).symm i))) ∈ A'.rel R) :
    HasGadget Q orac A ↔ HasGadget Q orac A' := by
  subst h
  exact hasGadget_congr e fun R s => he R s

end B0127
