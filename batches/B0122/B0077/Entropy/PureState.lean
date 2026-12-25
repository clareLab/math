module

public import B0077.Entropy.StrongSubadditivity
public import B0077.States.Marginal

@[expose] public section

namespace B0077

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

def combineConfigurations (T₁ T₂ : Finset ι)
    (w : ((Configuration D (fun i => i ∈ T₁ ∧ i ∉ T₂) ×
      Configuration D (fun i => i ∈ T₁ ∧ i ∈ T₂)) × Configuration D (fun i => i ∉ T₁ ∧ i ∈ T₂)) ×
      Configuration D (fun i => i ∉ T₁ ∧ i ∉ T₂)) : ∀ i, Fin (D i) :=
  fun i => if h₁ : i ∈ T₁ then (if h₂ : i ∈ T₂ then w.1.1.2 ⟨i, h₁, h₂⟩ else w.1.1.1 ⟨i, h₁, h₂⟩)
    else (if h₂ : i ∈ T₂ then w.1.2 ⟨i, h₁, h₂⟩ else w.2 ⟨i, h₁, h₂⟩)

omit [Fintype ι] [DecidableEq ι] in
theorem configuration_nonempty (hD : ∀ i, 0 < D i) (p : ι → Prop) :
    Nonempty (Configuration D p) :=
  ⟨fun i => ⟨0, hD i.1⟩⟩

set_option synthInstance.maxSize 256 in
theorem vonNeumannEntropy_union_add_inter_le (hD : ∀ i, 0 < D i) (ψ : (∀ i, Fin (D i)) → ℂ)
    (T₁ T₂ : Finset ι) :
    vonNeumannEntropy (reducedState ψ (T₁ ∪ T₂)) + vonNeumannEntropy (reducedState ψ (T₁ ∩ T₂)) ≤
      vonNeumannEntropy (reducedState ψ T₁) + vonNeumannEntropy (reducedState ψ T₂) := by
  have := configuration_nonempty hD (fun i => i ∈ T₁ ∧ i ∉ T₂)
  have := configuration_nonempty hD (fun i => i ∉ T₁ ∧ i ∈ T₂)
  set N := Matrix.of fun p (r : Configuration D (fun i => i ∉ T₁ ∧ i ∉ T₂)) =>
    ψ (combineConfigurations T₁ T₂ (p, r)) with hN
  have hU : vonNeumannEntropy (reducedState ψ (T₁ ∪ T₂)) = vonNeumannEntropy (N * Nᴴ) := by
    let g₁ : Configuration D (· ∈ T₁ ∪ T₂) ≃ (Configuration D (fun i => i ∈ T₁ ∧ i ∉ T₂) ×
        Configuration D (fun i => i ∈ T₁ ∧ i ∈ T₂)) × Configuration D (fun i => i ∉ T₁ ∧ i ∈ T₂) :=
      (splitEquiv (p₁ := (· ∈ T₁)) (p₂ := fun i => i ∉ T₁ ∧ i ∈ T₂)
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])).trans
      (Equiv.prodCongr (splitEquiv
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂]))
        (Equiv.refl _))
    let g₂ : Configuration D (· ∉ T₁ ∪ T₂) ≃ Configuration D (fun i => i ∉ T₁ ∧ i ∉ T₂) :=
      subtypeConfigEquiv (fun i => by simp only [mem_union]; tauto)
    rw [reducedState_eq_submatrix ψ _ g₁ g₂ (fun p r => ψ (combineConfigurations T₁ T₂ (p, r))) ?_,
      vonNeumannEntropy_submatrix _ (isHermitian_mul_conjTranspose_self _)]
    intro x z
    refine congrArg ψ (funext fun i => ?_)
    by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;>
      simp [g₁, g₂, combineConfigurations, splitEquiv_apply, subtypeConfigEquiv_apply,
        Equiv.piEquivPiSubtypeProd_symm_apply, h₁, h₂]
  have h₁ : vonNeumannEntropy (reducedState ψ T₁) = vonNeumannEntropy (partialTrace (N * Nᴴ)) := by
    let g₁ : Configuration D (· ∈ T₁) ≃ Configuration D (fun i => i ∈ T₁ ∧ i ∉ T₂) ×
        Configuration D (fun i => i ∈ T₁ ∧ i ∈ T₂) :=
      splitEquiv (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
    let g₂ : Configuration D (· ∉ T₁) ≃ Configuration D (fun i => i ∉ T₁ ∧ i ∈ T₂) ×
        Configuration D (fun i => i ∉ T₁ ∧ i ∉ T₂) :=
      splitEquiv (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
    rw [reducedState_eq_submatrix ψ _ g₁ g₂
      (fun p q => ψ (combineConfigurations T₁ T₂ ((p, q.1), q.2))) ?_,
      vonNeumannEntropy_submatrix _ (isHermitian_mul_conjTranspose_self _)]
    · congr 1
      ext p p'
      simp [hN, partialTrace, Matrix.mul_apply, Fintype.sum_prod_type]
    · intro x z
      refine congrArg ψ (funext fun i => ?_)
      by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;>
        simp [g₁, g₂, combineConfigurations, splitEquiv_apply,
          Equiv.piEquivPiSubtypeProd_symm_apply, h₁, h₂]
  have h₂ : vonNeumannEntropy (reducedState ψ T₂) =
      vonNeumannEntropy (partialTraceLeft (N * Nᴴ)) := by
    let g₁ : Configuration D (· ∈ T₂) ≃ Configuration D (fun i => i ∈ T₁ ∧ i ∈ T₂) ×
        Configuration D (fun i => i ∉ T₁ ∧ i ∈ T₂) :=
      splitEquiv (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
    let g₂ : Configuration D (· ∉ T₂) ≃ Configuration D (fun i => i ∈ T₁ ∧ i ∉ T₂) ×
        Configuration D (fun i => i ∉ T₁ ∧ i ∉ T₂) :=
      splitEquiv (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
    rw [reducedState_eq_submatrix ψ _ g₁ g₂
      (fun p q => ψ (combineConfigurations T₁ T₂ (((q.1, p.1), p.2), q.2))) ?_,
      vonNeumannEntropy_submatrix _ (isHermitian_mul_conjTranspose_self _)]
    · congr 1
      ext p p'
      simp [hN, partialTraceLeft, Matrix.mul_apply, Fintype.sum_prod_type]
    · intro x z
      refine congrArg ψ (funext fun i => ?_)
      by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;>
        simp [g₁, g₂, combineConfigurations, splitEquiv_apply,
          Equiv.piEquivPiSubtypeProd_symm_apply, h₁, h₂]
  have hI : vonNeumannEntropy (reducedState ψ (T₁ ∩ T₂)) =
      vonNeumannEntropy (partialTrace (partialTraceLeft (N * Nᴴ))) := by
    let g₁ : Configuration D (· ∈ T₁ ∩ T₂) ≃ Configuration D (fun i => i ∈ T₁ ∧ i ∈ T₂) :=
      subtypeConfigEquiv (fun i => mem_inter)
    let g₂ : Configuration D (· ∉ T₁ ∩ T₂) ≃ (Configuration D (fun i => i ∈ T₁ ∧ i ∉ T₂) ×
        Configuration D (fun i => i ∉ T₁ ∧ i ∈ T₂)) × Configuration D (fun i => i ∉ T₁ ∧ i ∉ T₂) :=
      (splitEquiv (p₁ := fun i => (i ∈ T₁ ∧ i ∉ T₂) ∨ (i ∉ T₁ ∧ i ∈ T₂))
        (p₂ := fun i => i ∉ T₁ ∧ i ∉ T₂)
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])).trans
      (Equiv.prodCongr (splitEquiv
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂])
        (fun i => by by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂]))
        (Equiv.refl _))
    rw [reducedState_eq_submatrix ψ _ g₁ g₂
      (fun b q => ψ (combineConfigurations T₁ T₂ (((q.1.1, b), q.1.2), q.2))) ?_,
      vonNeumannEntropy_submatrix _ (isHermitian_mul_conjTranspose_self _)]
    · congr 1
      ext b b'
      simp only [hN, partialTrace, partialTraceLeft, Matrix.mul_apply, Matrix.of_apply,
        conjTranspose_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    · intro x z
      refine congrArg ψ (funext fun i => ?_)
      by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;>
        simp [g₁, g₂, combineConfigurations, splitEquiv_apply, subtypeConfigEquiv_apply,
          Equiv.piEquivPiSubtypeProd_symm_apply, h₁, h₂]
  rw [hU, hI, h₁, h₂]
  exact strongSubadditivity N

theorem vonNeumannEntropy_reducedState_nonneg (ψ : (∀ i, Fin (D i)) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (A : Finset ι) : 0 ≤ vonNeumannEntropy (reducedState ψ A) :=
  vonNeumannEntropy_nonneg (posSemidef_reducedState ψ A) ((trace_reducedState ψ A).trans hψ)

theorem vonNeumannEntropy_union_le (hD : ∀ i, 0 < D i) (ψ : (∀ i, Fin (D i)) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (T₁ T₂ : Finset ι) :
    vonNeumannEntropy (reducedState ψ (T₁ ∪ T₂)) ≤
      vonNeumannEntropy (reducedState ψ T₁) + vonNeumannEntropy (reducedState ψ T₂) := by
  have h := vonNeumannEntropy_union_add_inter_le hD ψ T₁ T₂
  have h' := vonNeumannEntropy_reducedState_nonneg ψ hψ (T₁ ∩ T₂)
  linarith

theorem vonNeumannEntropy_le_union_add (hD : ∀ i, 0 < D i) (ψ : (∀ i, Fin (D i)) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) {T₁ T₂ : Finset ι} (h : Disjoint T₁ T₂) :
    vonNeumannEntropy (reducedState ψ T₁) ≤
      vonNeumannEntropy (reducedState ψ (T₁ ∪ T₂)) + vonNeumannEntropy (reducedState ψ T₂) := by
  have e : T₁ᶜ = T₂ ∪ (T₁ ∪ T₂)ᶜ := by
    have hd := Finset.disjoint_left.mp h
    ext i
    by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp_all
  have h' := vonNeumannEntropy_union_le hD ψ hψ T₂ (T₁ ∪ T₂)ᶜ
  rw [← e, vonNeumannEntropy_reducedState_compl, vonNeumannEntropy_reducedState_compl] at h'
  linarith

theorem vonNeumannEntropy_sdiff_add_sdiff_le (hD : ∀ i, 0 < D i) (ψ : (∀ i, Fin (D i)) → ℂ)
    (T₁ T₂ : Finset ι) :
    vonNeumannEntropy (reducedState ψ (T₁ \ T₂)) + vonNeumannEntropy (reducedState ψ (T₂ \ T₁)) ≤
      vonNeumannEntropy (reducedState ψ T₁) + vonNeumannEntropy (reducedState ψ T₂) := by
  have h := vonNeumannEntropy_union_add_inter_le hD ψ T₁ T₂ᶜ
  have e1 : T₁ ∪ T₂ᶜ = (T₂ \ T₁)ᶜ := by
    ext i
    by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [h₁, h₂]
  have e2 : T₁ ∩ T₂ᶜ = T₁ \ T₂ := by
    ext i
    simp
  rw [e1, e2, vonNeumannEntropy_reducedState_compl, vonNeumannEntropy_reducedState_compl] at h
  linarith

end B0077
