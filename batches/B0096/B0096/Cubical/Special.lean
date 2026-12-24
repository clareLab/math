module

public import B0096.Cubical.Basic

@[expose] public section

namespace B0096

namespace PrecubicalSet

variable {X : PrecubicalSet} {Θ : Type*} {ℓ : X.cube 1 → Θ}

theorem Parallel.label_eq (h1 : ∀ (x : X.cube 2) (i : Fin 2), ℓ (X.face i false x) =
    ℓ (X.face i true x)) {e f : X.cube 1} (h : X.Parallel e f) : ℓ e = ℓ f := by
  induction h with
  | rel e f h =>
    obtain ⟨x, i, rfl, rfl⟩ := h
    exact h1 x i
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem isSpecial_of_labelling (hX : X.IsNonpositivelyCurved)
    (h1 : ∀ (x : X.cube 2) (i : Fin 2), ℓ (X.face i false x) = ℓ (X.face i true x))
    (h2 : ∀ x : X.cube 2, ℓ (X.face 1 false x) ≠ ℓ (X.face 0 false x))
    (h3 : ∀ (e f : X.cube 1) (b : Bool), X.face 0 b e = X.face 0 b f → ℓ e = ℓ f → e = f)
    (h4 : ∀ (e f : X.cube 1) (b c : Bool), X.face 0 b e = X.face 0 c f → (e, b) ≠ (f, c) →
      ∀ x : X.cube 2, ℓ (X.face 1 false x) = ℓ e → ℓ (X.face 0 false x) = ℓ f →
      ∃ (y : X.cube 2) (ε : Fin 2 → Bool), Set.range (X.germ y ε) = {(e, b), (f, c)}) :
    X.IsSpecial :=
  ⟨hX, fun x hp => h2 x (hp.label_eq h1), fun e f b he hp => h3 e f b he (hp.label_eq h1),
    fun e f b c he hne ⟨x, hx1, hx2⟩ => h4 e f b c he hne x (hx1.label_eq h1)
      (hx2.label_eq h1)⟩

end PrecubicalSet

end B0096
