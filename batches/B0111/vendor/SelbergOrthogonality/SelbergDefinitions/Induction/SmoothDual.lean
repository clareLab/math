module

public import SelbergDefinitions.Statement.Representation
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

noncomputable section

open Filter Finset Matrix
open scoped Topology ContDiff
open Selberg

namespace Selberg.Induction

variable {n : ℕ}

open Classical in
def dualRealFun {V : Submodule ℂ (AdelicGL n → ℂ)} (k : GL (Fin n) ℝ) (Λ : V →ₗ[ℂ] ℂ) : V → ℂ :=
  fun φ => if h : rightReal k⁻¹ φ.1 ∈ V then Λ ⟨rightReal k⁻¹ φ.1, h⟩ else 0

def SmoothDual (V W : Submodule ℂ (AdelicGL n → ℂ)) : Submodule ℂ (V →ₗ[ℂ] ℂ) where
  carrier := {Λ : V →ₗ[ℂ] ℂ |
    (∀ φ : V, φ.1 ∈ W → Λ φ = 0) ∧
    (∃ U : Subgroup (GL (Fin n) FiniteAdeles),
      IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
      ∀ u ∈ U, ∀ (φ : V) (h : rightFinite u⁻¹ φ.1 ∈ V), Λ ⟨rightFinite u⁻¹ φ.1, h⟩ = Λ φ) ∧
    FiniteDimensional ℂ
      (Submodule.span ℂ {f : V → ℂ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ f = dualRealFun k Λ})}
  zero_mem' := by
    refine ⟨fun _ _ => rfl, ⟨⊤, by simp, fun _ _ _ _ => rfl⟩, ?_⟩
    refine Submodule.finiteDimensional_of_le (S₂ := (⊥ : Submodule ℂ (V → ℂ))) ?_
    rw [Submodule.span_le]
    rintro _ ⟨k, -, rfl⟩
    have hzero : dualRealFun (V := V) k 0 = 0 := by
      funext φ
      simp [dualRealFun]
    rw [hzero]
    exact Submodule.zero_mem _
  add_mem' {Λ₁ Λ₂} h₁ h₂ := by
    obtain ⟨hw₁, ⟨U₁, hU₁, hu₁⟩, hk₁⟩ := h₁
    obtain ⟨hw₂, ⟨U₂, hU₂, hu₂⟩, hk₂⟩ := h₂
    refine ⟨fun φ hφ => by simp [hw₁ φ hφ, hw₂ φ hφ],
      ⟨U₁ ⊓ U₂, hU₁.inter hU₂, fun u hu φ hφ => by
        simp [hu₁ u hu.1 φ hφ, hu₂ u hu.2 φ hφ]⟩, ?_⟩
    refine Submodule.finiteDimensional_of_le (S₂ :=
      Submodule.span ℂ {f : V → ℂ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ f = dualRealFun k Λ₁} ⊔
      Submodule.span ℂ {f : V → ℂ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ f = dualRealFun k Λ₂}) ?_
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    have hadd : dualRealFun k (Λ₁ + Λ₂) = dualRealFun k Λ₁ + dualRealFun k Λ₂ := by
      funext φ
      by_cases h : rightReal k⁻¹ φ.1 ∈ V <;> simp [dualRealFun, h]
    rw [hadd]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, hk, rfl⟩)
      (Submodule.subset_span ⟨k, hk, rfl⟩)
  smul_mem' c Λ hΛ := by
    obtain ⟨hw, ⟨U, hU, hu⟩, hk⟩ := hΛ
    refine ⟨fun φ hφ => by simp [hw φ hφ],
      ⟨U, hU, fun u hmem φ hφ => by simp [hu u hmem φ hφ]⟩, ?_⟩
    refine Submodule.finiteDimensional_of_le (S₂ :=
      Submodule.span ℂ {f : V → ℂ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ f = dualRealFun k Λ}) ?_
    rw [Submodule.span_le]
    rintro _ ⟨k, hko, rfl⟩
    have hsmul : dualRealFun k (c • Λ) = c • dualRealFun k Λ := by
      funext φ
      by_cases h : rightReal k⁻¹ φ.1 ∈ V <;> simp [dualRealFun, h]
    rw [hsmul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, hko, rfl⟩)

def vFinite (π : AdmissibleRepresentation n) (h : GL (Fin n) FiniteAdeles) : π.V →ₗ[ℂ] π.V where
  toFun φ := ⟨rightFinite h φ.1, π.stableV.1 φ.1 φ.2 h⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def vReal (π : AdmissibleRepresentation n) (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) :
    π.V →ₗ[ℂ] π.V where
  toFun φ := ⟨rightReal k φ.1, π.stableV.2.1 φ.1 φ.2 k hk⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def vLie (π : AdmissibleRepresentation n) (X : Matrix (Fin n) (Fin n) ℝ) : π.V →ₗ[ℂ] π.V := by
  have hs : ∀ (φ : π.V) (g : AdelicGL n),
      DifferentiableAt ℝ (fun t : ℝ => φ.1 (g.1 * expGL (t • X), g.2)) 0 := by
    intro φ g
    classical
    let F : (Fin n → Fin n → ℝ) → ℂ := fun M =>
      if hM : IsUnit (Matrix.of M) then φ.1 (hM.unit, g.2) else 0
    let γ : ℝ → (Fin n → Fin n → ℝ) := fun t => fun i j =>
      ((g.1 : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (t • X)) i j
    have hγu : ∀ t, IsUnit (Matrix.of (γ t)) := fun t => (g.1 * expGL (t • X)).isUnit
    have hfun : (fun t : ℝ => φ.1 (g.1 * expGL (t • X), g.2)) = F ∘ γ := by
      funext t
      simp only [Function.comp, F, dite_eq_left (hγu t)]
      rw [show (hγu t).unit = g.1 * expGL (t • X) from Units.ext rfl]
    have hopen : IsOpen {M : Fin n → Fin n → ℝ | IsUnit (Matrix.of M)} := by
      have he : {M : Fin n → Fin n → ℝ | IsUnit (Matrix.of M)} =
          (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) ⁻¹' {0}ᶜ := by
        ext M
        simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rw [he]
      exact isOpen_compl_singleton.preimage (Continuous.matrix_det continuous_id)
    have hF : DifferentiableAt ℝ F (γ 0) :=
      (((π.smooth φ.1 φ.2).1 g.2).differentiableOn (by simp)).differentiableAt
        (hopen.mem_nhds (hγu 0))
    have hExp (i j : Fin n) : DifferentiableAt ℝ (fun t : ℝ => NormedSpace.exp (t • X) i j) 0 := by
      let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
      have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
      let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
      exact (L.hasFDerivAt.comp_hasDerivAt 0 h).differentiableAt
    have hγ : DifferentiableAt ℝ γ 0 := by
      rw [differentiableAt_pi]
      intro i
      rw [differentiableAt_pi]
      intro j
      simp only [γ, Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun k _ => (differentiableAt_const _).mul (hExp k j)
    rw [hfun]
    exact hF.comp 0 hγ
  refine
    { toFun := fun φ => ⟨lieDeriv X φ.1, π.stableV.2.2 φ.1 φ.2 X⟩
      map_add' := fun φ ψ => Subtype.ext ?_
      map_smul' := fun c φ => Subtype.ext ?_ }
  · funext g
    exact deriv_add (hs φ g) (hs ψ g)
  · funext g
    exact deriv_const_smul_field (f := fun t : ℝ => φ.1 (g.1 * expGL (t • X), g.2)) c

def quotFinite (π : AdmissibleRepresentation n) (h : GL (Fin n) FiniteAdeles) :
    (π.V ⧸ π.W.comap π.V.subtype) →ₗ[ℂ] (π.V ⧸ π.W.comap π.V.subtype) :=
  (π.W.comap π.V.subtype).mapQ (π.W.comap π.V.subtype) (vFinite π h)
    fun φ hφ => π.stableW.1 φ.1 hφ h

def quotReal (π : AdmissibleRepresentation n) (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) :
    (π.V ⧸ π.W.comap π.V.subtype) →ₗ[ℂ] (π.V ⧸ π.W.comap π.V.subtype) :=
  (π.W.comap π.V.subtype).mapQ (π.W.comap π.V.subtype) (vReal π k hk)
    fun φ hφ => π.stableW.2.1 φ.1 hφ k hk

def quotLie (π : AdmissibleRepresentation n) (X : Matrix (Fin n) (Fin n) ℝ) :
    (π.V ⧸ π.W.comap π.V.subtype) →ₗ[ℂ] (π.V ⧸ π.W.comap π.V.subtype) :=
  (π.W.comap π.V.subtype).mapQ (π.W.comap π.V.subtype) (vLie π X)
    fun φ hφ => π.stableW.2.2 φ.1 hφ X

def GenuineSelfDual (π : AdmissibleRepresentation n) : Prop :=
  ∃ Φ : (π.V ⧸ π.W.comap π.V.subtype) ≃ₗ[ℂ] SmoothDual π.V π.W,
    (∀ (h : GL (Fin n) FiniteAdeles) x (φ : π.V),
      (Φ (quotFinite π h x)).1 φ = (Φ x).1 ⟨rightFinite h⁻¹ φ.1, π.stableV.1 φ.1 φ.2 h⁻¹⟩) ∧
    (∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) x (φ : π.V),
      (Φ (quotReal π k hk x)).1 φ =
        (Φ x).1 ⟨rightReal k⁻¹ φ.1, π.stableV.2.1 φ.1 φ.2 k⁻¹ (by
          unfold IsOrthogonal at hk ⊢
          have hT : ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = (k : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            calc
              _ = ((k : Matrix (Fin n) (Fin n) ℝ)ᵀ * k) * ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
                rw [hk, Matrix.one_mul]
              _ = _ := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
          rw [hT, Matrix.transpose_transpose, ← hT, ← Units.val_mul, mul_inv_cancel, Units.val_one])⟩) ∧
    (∀ (X : Matrix (Fin n) (Fin n) ℝ) x (φ : π.V),
      (Φ (quotLie π X x)).1 φ = -(Φ x).1 ⟨lieDeriv X φ.1, π.stableV.2.2 φ.1 φ.2 X⟩)

end Selberg.Induction
