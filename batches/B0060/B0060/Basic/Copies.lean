module

public import B0060.Basic.Corner
public import B0060.Basic.TensorFD
public import B0060.Basic.TensorTrace

@[expose] public section

namespace B0060

open Statements
open scoped ComplexOrder

universe u v

theorem exists_commCopies (k : ModelClass) (ℬ : Type u) (𝒟 : Type v) [CStarAlgebra ℬ]
    [CStarAlgebra 𝒟] (hℬ : k.model ℬ) (h𝒟 : k.model 𝒟) :
    ∃ (𝒞 : Type (max u v)) (_ : CStarAlgebra 𝒞) (ι : ℬ →⋆ₐ[ℂ] 𝒞) (ι' : 𝒟 →⋆ₐ[ℂ] 𝒞),
      k.model 𝒞 ∧ ∀ b d, Commute (ι b) (ι' d) := by
  let _ := CStarAlgebra.spectralOrder ℬ
  let _ := CStarAlgebra.spectralOrderedRing ℬ
  let _ := CStarAlgebra.spectralOrder 𝒟
  let _ := CStarAlgebra.spectralOrderedRing 𝒟
  have hnℬ := k.nontrivial hℬ
  have hn𝒟 := k.nontrivial h𝒟
  cases k with
  | finDim =>
    obtain ⟨f, hf⟩ := exists_state (𝒜 := ℬ)
    obtain ⟨g, hg⟩ := exists_state (𝒜 := 𝒟)
    have := hℬ.2
    have := h𝒟.2
    exact ⟨copiesAlg f g, inferInstance, leftHom f g, rightHom f g,
      ⟨copiesAlg_nontrivial hf hg, copiesAlg_finiteDimensional f g⟩, leftHom_commute⟩
  | faithfulTrace =>
    obtain ⟨_, τ, hτ, -⟩ := hℬ
    obtain ⟨_, ρ, hρ, -⟩ := h𝒟
    obtain ⟨f, hf⟩ := exists_posMap_of_tracialState τ hτ
    obtain ⟨g, hg⟩ := exists_posMap_of_tracialState ρ hρ
    have hf1 : f 1 = 1 := by rw [hf]; exact hτ.1
    have hg1 : g 1 = 1 := by rw [hg]; exact hρ.1
    have htf : ∀ a b, f (a * b) = f (b * a) := fun a b => by rw [hf, hf]; exact hτ.2.2 a b
    have htg : ∀ a b, g (a * b) = g (b * a) := fun a b => by rw [hg, hg]; exact hρ.2.2 a b
    exact ⟨copiesAlg f g, inferInstance, leftHom f g, rightHom f g,
      ⟨copiesAlg_nontrivial hf1 hg1, productState f g,
        productState_faithful_tracial hf1 hg1 htf htg⟩,
      leftHom_commute⟩
  | cstar =>
    obtain ⟨f, hf⟩ := exists_state (𝒜 := ℬ)
    obtain ⟨g, hg⟩ := exists_state (𝒜 := 𝒟)
    exact ⟨copiesAlg f g, inferInstance, leftHom f g, rightHom f g, copiesAlg_nontrivial hf hg,
      leftHom_commute⟩

theorem exists_commCopies_ne (ℬ : Type u) (𝒟 : Type v) [CStarAlgebra ℬ] [CStarAlgebra 𝒟]
    [Nontrivial ℬ] [Nontrivial 𝒟] (X : 𝒟) (hX : X ≠ 0) :
    ∃ (𝒞 : Type (max u v)) (_ : CStarAlgebra 𝒞) (ι : ℬ →⋆ₐ[ℂ] 𝒞) (ι' : 𝒟 →⋆ₐ[ℂ] 𝒞),
      Nontrivial 𝒞 ∧ (∀ b d, Commute (ι b) (ι' d)) ∧ ι' X ≠ 0 := by
  let _ := CStarAlgebra.spectralOrder ℬ
  let _ := CStarAlgebra.spectralOrderedRing ℬ
  let _ := CStarAlgebra.spectralOrder 𝒟
  let _ := CStarAlgebra.spectralOrderedRing 𝒟
  obtain ⟨f, hf⟩ := exists_state (𝒜 := ℬ)
  obtain ⟨g, hg, hgX⟩ := exists_norming_state X hX
  exact ⟨copiesAlg f g, inferInstance, leftHom f g, rightHom f g, copiesAlg_nontrivial hf hg,
    leftHom_commute, rightHom_ne_zero hf X hgX⟩

theorem exists_commCopies_three (k : ModelClass) (ℬ 𝒜 : Type u) [CStarAlgebra ℬ] [CStarAlgebra 𝒜]
    (hℬ : k.model ℬ) (h𝒜 : k.model 𝒜) :
    ∃ (𝒞 : Type u) (_ : CStarAlgebra 𝒞) (ν : ℬ →⋆ₐ[ℂ] 𝒞) (ι : 𝒜 →⋆ₐ[ℂ] 𝒞)
      (μ : M₂ →⋆ₐ[ℂ] 𝒞), k.model 𝒞 ∧ (∀ b a, Commute (ν b) (ι a)) ∧
        (∀ b m, Commute (ν b) (μ m)) ∧ ∀ a m, Commute (ι a) (μ m) := by
  obtain ⟨𝒞₁, _, ν₁, ι₁, h₁, hc₁⟩ := exists_commCopies k ℬ 𝒜 hℬ h𝒜
  obtain ⟨𝒞, _, κ, μ, h, hc⟩ := exists_commCopies k 𝒞₁ M₂ h₁ k.m₂
  exact ⟨𝒞, inferInstance, κ.comp ν₁, κ.comp ι₁, μ, h, fun b a => (hc₁ b a).map κ,
    fun b m => hc (ν₁ b) m, fun a m => hc (ι₁ a) m⟩

end B0060
