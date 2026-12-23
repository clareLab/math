module

public import B0060.Basic.Models
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

namespace B0060

open Statements
open scoped ComplexOrder

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

theorem exists_posMap_of_norm_eq (g : 𝒜 →L[ℂ] ℂ) (hg : (‖g‖ : ℂ) = g 1) :
    ∃ f : 𝒜 →ₚ[ℂ] ℂ, ∀ a, f a = g a :=
  ⟨{ toLinearMap := g.toLinearMap
     monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr hg }, fun _ => rfl⟩

theorem exists_state [Nontrivial 𝒜] : ∃ f : 𝒜 →ₚ[ℂ] ℂ, f 1 = 1 := by
  obtain ⟨g, hg1, hg⟩ := exists_dual_vector' ℂ (1 : 𝒜)
  rw [CStarRing.norm_one, RCLike.ofReal_one] at hg
  obtain ⟨f, hf⟩ := exists_posMap_of_norm_eq g (by rw [hg1, hg, Complex.ofReal_one])
  exact ⟨f, by rw [hf, hg]⟩

theorem exists_posMap_of_tracialState (τ : 𝒜 →ₗ[ℂ] ℂ) (hτ : IsTracialState τ) :
    ∃ f : 𝒜 →ₚ[ℂ] ℂ, ∀ a, f a = τ a := by
  refine ⟨PositiveLinearMap.mk₀ τ fun x hx => ?_, fun _ => rfl⟩
  rw [StarOrderedRing.nonneg_iff] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    exact hτ.2.1 s
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_nonneg hy hz

theorem exists_norming_state [Nontrivial 𝒜] (X : 𝒜) (hX : X ≠ 0) :
    ∃ g : 𝒜 →ₚ[ℂ] ℂ, g 1 = 1 ∧ g (star X * X) ≠ 0 := by
  have hYnn : 0 ≤ star X * X := star_mul_self_nonneg X
  have hYne : ‖star X * X‖ ≠ 0 := by
    rw [CStarRing.norm_star_mul_self]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hX) (norm_ne_zero_iff.mpr hX)
  have : IsStarNormal (star X * X) := (IsSelfAdjoint.star_mul_self X).isStarNormal
  let S := StarAlgebra.elemental ℂ (star X * X)
  have hS : IsClosed (S : Set 𝒜) := StarAlgebra.elemental.isClosed ℂ (star X * X)
  have : Nontrivial S := ⟨⟨1, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  let y : S := ⟨star X * X, StarAlgebra.elemental.self_mem ℂ (star X * X)⟩
  have hspec : ((‖star X * X‖ : ℝ) : ℂ) ∈ spectrum ℂ y := by
    rw [StarSubalgebra.spectrum_eq S]
    exact (spectrum.algebraMap_mem_iff ℂ).mpr (CStarAlgebra.norm_mem_spectrum_of_nonneg _ hYnn)
  obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hspec
  have hφle : ∀ z : S, ‖φ z‖ ≤ ‖z‖ := fun z =>
    spectrum.norm_le_norm_of_mem (AlgHom.apply_mem_spectrum φ z)
  let p : Submodule ℂ 𝒜 := Subalgebra.toSubmodule S.toSubalgebra
  let F₀ : p →ₗ[ℂ] ℂ :=
    { toFun := fun v => φ ⟨v.1, v.2⟩
      map_add' := fun v w => map_add φ (⟨v.1, v.2⟩ : S) ⟨w.1, w.2⟩
      map_smul' := fun c v => map_smul φ c (⟨v.1, v.2⟩ : S) }
  let F : StrongDual ℂ p := F₀.mkContinuous 1 fun v => by
    rw [one_mul]
    exact hφle ⟨v.1, v.2⟩
  obtain ⟨g, hgF, hgn⟩ := exists_extension_norm_eq p F
  have hgnorm : ‖g‖ ≤ 1 := by
    rw [hgn]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have h1p : (1 : 𝒜) ∈ p := S.one_mem
  have hg1 : g 1 = 1 := by
    calc g 1 = F ⟨1, h1p⟩ := hgF ⟨1, h1p⟩
      _ = 1 := map_one φ
  have hgnorm' : ‖g‖ = 1 := by
    refine le_antisymm hgnorm ?_
    simpa [hg1] using g.le_opNorm 1
  obtain ⟨f, hf⟩ := exists_posMap_of_norm_eq g (by rw [hgnorm', hg1, Complex.ofReal_one])
  refine ⟨f, by rw [hf, hg1], ?_⟩
  have hYp : star X * X ∈ p := StarAlgebra.elemental.self_mem ℂ (star X * X)
  calc f (star X * X) = F ⟨star X * X, hYp⟩ := (hf _).trans (hgF ⟨star X * X, hYp⟩)
    _ = φ y := rfl
    _ ≠ 0 := by
      rw [hφ]
      exact_mod_cast hYne

end B0060
