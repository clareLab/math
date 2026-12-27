module

public import B0077.States.Complement

@[expose] public section

namespace B0077

open Matrix Finset

variable {ι : Type*} {D : ι → ℕ}

variable (D) in
abbrev Configuration (p : ι → Prop) : Type _ := ∀ i : {i // p i}, Fin (D i)

def splitEquiv {p p₁ p₂ : ι → Prop} [DecidablePred p₁] (h : ∀ i, p i ↔ p₁ i ∨ p₂ i)
    (hd : ∀ i, p₁ i → ¬ p₂ i) :
    Configuration D p ≃ Configuration D p₁ × Configuration D p₂ where
  toFun y := (fun i => y ⟨i.1, (h i.1).2 (Or.inl i.2)⟩, fun i => y ⟨i.1, (h i.1).2 (Or.inr i.2)⟩)
  invFun u i := if h₁ : p₁ i.1 then u.1 ⟨i.1, h₁⟩ else u.2 ⟨i.1, ((h i.1).1 i.2).resolve_left h₁⟩
  left_inv y := by
    funext i
    by_cases h₁ : p₁ i.1 <;> simp [h₁]
  right_inv u := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [i.2]
    · have hn : ¬ p₁ i.1 := fun h' => hd i.1 h' i.2
      simp [hn]

theorem splitEquiv_apply {p p₁ p₂ : ι → Prop} [DecidablePred p₁] (h : ∀ i, p i ↔ p₁ i ∨ p₂ i)
    (hd : ∀ i, p₁ i → ¬ p₂ i) (y : Configuration D p) :
    splitEquiv h hd y =
      (fun i : {i // p₁ i} => y ⟨i.1, (h i.1).2 (Or.inl i.2)⟩,
        fun i : {i // p₂ i} => y ⟨i.1, (h i.1).2 (Or.inr i.2)⟩) :=
  rfl

theorem subtypeConfigEquiv_apply {p q : ι → Prop} (h : ∀ i, p i ↔ q i) (y : Configuration D p) :
    subtypeConfigEquiv h y = fun i : {i // q i} => y ⟨i.1, (h i.1).mpr i.2⟩ := rfl

theorem reducedState_eq_submatrix [Fintype ι] [DecidableEq ι] {P Q : Type*} [Fintype Q]
    (ψ : (∀ i, Fin (D i)) → ℂ)
    (A : Finset ι) (gA : Configuration D (· ∈ A) ≃ P) (gB : Configuration D (· ∉ A) ≃ Q)
    (Ψ : P → Q → ℂ)
    (h : ∀ x z, Ψ (gA x) (gB z) =
      ψ ((Equiv.piEquivPiSubtypeProd (· ∈ A) (fun i => Fin (D i))).symm (x, z))) :
    reducedState ψ A = (Matrix.of Ψ * (Matrix.of Ψ)ᴴ).submatrix gA gA := by
  ext x x'
  simp only [reducedState, submatrix_apply, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply]
  exact Fintype.sum_equiv gB _ _ fun z => by rw [h, h]

end B0077
