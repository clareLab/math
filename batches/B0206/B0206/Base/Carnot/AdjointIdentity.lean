module

public import B0206.Base.Carnot.LeftInvariantField

@[expose] public section

namespace B0206.Base

namespace Stratification

open scoped ContDiff

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_infty_leftInvariantField {φ : CoordinateSpace 𝔤 → F} (hφ : ContDiff ℝ ∞ φ)
    (Z : CoordinateSpace 𝔤) : ContDiff ℝ ∞ (σ.leftInvariantField Z φ) :=
  σ.contDiff_leftInvariantField (by rw [ENat.coe_top_add_one]; exact hφ) Z

theorem leftInvariantField_zero_right (Z : CoordinateSpace 𝔤) :
    σ.leftInvariantField Z (0 : CoordinateSpace 𝔤 → F) = 0 := by
  funext x
  simp [leftInvariantField]

noncomputable def iteratedFieldCommutator (X Y : CoordinateSpace 𝔤) :
    ℕ → (CoordinateSpace 𝔤 → F) → CoordinateSpace 𝔤 → F
  | 0 => fun φ => σ.leftInvariantField Y φ
  | k + 1 => fun φ => σ.leftInvariantField X (iteratedFieldCommutator X Y k φ) -
      iteratedFieldCommutator X Y k (σ.leftInvariantField X φ)

noncomputable def fieldCommutatorRemainder (X Y : CoordinateSpace 𝔤) :
    ℕ → (CoordinateSpace 𝔤 → F) → CoordinateSpace 𝔤 → F
  | 0 => fun _ => 0
  | k + 1 => fun φ => σ.iteratedFieldCommutator X Y k φ -
      fieldCommutatorRemainder X Y k (σ.leftInvariantField X φ)

noncomputable def adjointIterate (X Y : CoordinateSpace 𝔤) (k : ℕ) : CoordinateSpace 𝔤 :=
  (coordinateBracket 𝔤 X)^[k] Y

theorem contDiff_iteratedFieldCommutator (X Y : CoordinateSpace 𝔤) :
    ∀ (k : ℕ) {φ : CoordinateSpace 𝔤 → F}, ContDiff ℝ ∞ φ →
      ContDiff ℝ ∞ (σ.iteratedFieldCommutator X Y k φ)
  | 0, _, hφ => σ.contDiff_infty_leftInvariantField hφ Y
  | k + 1, _, hφ =>
    (σ.contDiff_infty_leftInvariantField (contDiff_iteratedFieldCommutator X Y k hφ) X).sub
      (contDiff_iteratedFieldCommutator X Y k (σ.contDiff_infty_leftInvariantField hφ X))

theorem contDiff_fieldCommutatorRemainder (X Y : CoordinateSpace 𝔤) :
    ∀ (k : ℕ) {φ : CoordinateSpace 𝔤 → F}, ContDiff ℝ ∞ φ →
      ContDiff ℝ ∞ (σ.fieldCommutatorRemainder X Y k φ)
  | 0, _, _ => contDiff_const
  | k + 1, _, hφ => (σ.contDiff_iteratedFieldCommutator X Y k hφ).sub
      (contDiff_fieldCommutatorRemainder X Y k (σ.contDiff_infty_leftInvariantField hφ X))

theorem hasCompactSupport_iteratedFieldCommutator (X Y : CoordinateSpace 𝔤) :
    ∀ (k : ℕ) {φ : CoordinateSpace 𝔤 → F}, HasCompactSupport φ →
      HasCompactSupport (σ.iteratedFieldCommutator X Y k φ)
  | 0, _, hφ => σ.hasCompactSupport_leftInvariantField hφ Y
  | k + 1, _, hφ =>
    (σ.hasCompactSupport_leftInvariantField
      (hasCompactSupport_iteratedFieldCommutator X Y k hφ) X).sub
      (hasCompactSupport_iteratedFieldCommutator X Y k
        (σ.hasCompactSupport_leftInvariantField hφ X))

theorem hasCompactSupport_fieldCommutatorRemainder (X Y : CoordinateSpace 𝔤) :
    ∀ (k : ℕ) {φ : CoordinateSpace 𝔤 → F}, HasCompactSupport φ →
      HasCompactSupport (σ.fieldCommutatorRemainder X Y k φ)
  | 0, _, _ => HasCompactSupport.zero
  | k + 1, _, hφ => (σ.hasCompactSupport_iteratedFieldCommutator X Y k hφ).sub
      (hasCompactSupport_fieldCommutatorRemainder X Y k
        (σ.hasCompactSupport_leftInvariantField hφ X))

theorem iteratedFieldCommutator_eq_add (X Y : CoordinateSpace 𝔤) :
    ∀ (k : ℕ) {φ : CoordinateSpace 𝔤 → F}, ContDiff ℝ ∞ φ →
      σ.iteratedFieldCommutator X Y k φ =
        σ.leftInvariantField X (σ.fieldCommutatorRemainder X Y k φ) +
          ((-1 : ℝ) ^ k) • σ.leftInvariantField Y ((σ.leftInvariantField X)^[k] φ)
  | 0, φ, _ => by
    simp [iteratedFieldCommutator, fieldCommutatorRemainder, σ.leftInvariantField_zero_right]
  | k + 1, φ, hφ => by
    have hLφ := σ.contDiff_infty_leftInvariantField hφ X
    have ih := iteratedFieldCommutator_eq_add X Y k hLφ
    have hT := (σ.contDiff_iteratedFieldCommutator X Y k hφ).differentiable (by simp)
    have hU := (σ.contDiff_fieldCommutatorRemainder X Y k hLφ).differentiable (by simp)
    show σ.leftInvariantField X (σ.iteratedFieldCommutator X Y k φ) -
        σ.iteratedFieldCommutator X Y k (σ.leftInvariantField X φ) =
      σ.leftInvariantField X (σ.iteratedFieldCommutator X Y k φ -
        σ.fieldCommutatorRemainder X Y k (σ.leftInvariantField X φ)) +
        ((-1 : ℝ) ^ (k + 1)) • σ.leftInvariantField Y
          ((σ.leftInvariantField X)^[k] (σ.leftInvariantField X φ))
    rw [ih, σ.leftInvariantField_sub hT hU, pow_succ, mul_neg_one,
      neg_smul]
    abel

variable (h2 : 2 ≤ σ.step)
include h2

omit h2 in
theorem adjointIterate_succ (X Y : CoordinateSpace 𝔤) (k : ℕ) :
    adjointIterate X Y (k + 1) = coordinateBracket 𝔤 X (adjointIterate X Y k) :=
  Function.iterate_succ_apply' _ _ _

omit h2 in
theorem adjointIterate_mem (X Y : CoordinateSpace 𝔤) :
    ∀ k : ℕ, (coordinateEquiv 𝔤).symm (adjointIterate X Y k) ∈ σ.lowerCentralPiece (k + 1)
  | 0 => σ.mem_lowerCentralPiece_of_le_one le_rfl _
  | k + 1 => by
    rw [adjointIterate_succ, coordinateBracket_apply, LinearEquiv.symm_apply_apply]
    exact σ.lie_mem_lowerCentralPiece _ (adjointIterate_mem X Y k)

omit h2 in
theorem adjointIterate_step (X Y : CoordinateSpace 𝔤) : adjointIterate X Y σ.step = 0 := by
  have h := σ.adjointIterate_mem X Y σ.step
  rw [σ.lowerCentralPiece_step_succ, Submodule.mem_bot] at h
  simpa using congrArg (coordinateEquiv 𝔤) h

theorem iteratedFieldCommutator_eq (X Y : CoordinateSpace 𝔤) :
    ∀ (k : ℕ) {φ : CoordinateSpace 𝔤 → F}, ContDiff ℝ ∞ φ →
      σ.iteratedFieldCommutator X Y k φ = σ.leftInvariantField (adjointIterate X Y k) φ
  | 0, _, _ => rfl
  | k + 1, φ, hφ => by
    have hLφ := σ.contDiff_infty_leftInvariantField hφ X
    show σ.leftInvariantField X (σ.iteratedFieldCommutator X Y k φ) -
        σ.iteratedFieldCommutator X Y k (σ.leftInvariantField X φ) = _
    rw [iteratedFieldCommutator_eq X Y k hφ, iteratedFieldCommutator_eq X Y k hLφ,
      adjointIterate_succ]
    funext x
    exact σ.leftInvariantField_lie h2 (by simpa using contDiff_infty.1 hφ 2) X
      (adjointIterate X Y k) x

theorem exists_leftInvariantField_iterate_eq {φ : CoordinateSpace 𝔤 → F} (hφ : ContDiff ℝ ∞ φ)
    (X Y : CoordinateSpace 𝔤) : ∃ ψ : CoordinateSpace 𝔤 → F, ContDiff ℝ ∞ ψ ∧
      (HasCompactSupport φ → HasCompactSupport ψ) ∧
      σ.leftInvariantField Y ((σ.leftInvariantField X)^[σ.step] φ) =
        σ.leftInvariantField X ψ := by
  refine ⟨(-(-1 : ℝ) ^ σ.step) • σ.fieldCommutatorRemainder X Y σ.step φ,
    (σ.contDiff_fieldCommutatorRemainder X Y σ.step hφ).const_smul _,
    fun hc => (σ.hasCompactSupport_fieldCommutatorRemainder X Y σ.step hc).mono
      (Function.support_const_smul_subset _ _), ?_⟩
  have h0 := σ.iteratedFieldCommutator_eq h2 X Y σ.step hφ
  rw [σ.adjointIterate_step, σ.leftInvariantField_zero_left,
    σ.iteratedFieldCommutator_eq_add X Y σ.step hφ] at h0
  have hdiff := (σ.contDiff_fieldCommutatorRemainder X Y σ.step hφ).differentiable
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [σ.leftInvariantField_smul _ hdiff]
  have hsq : ((-1 : ℝ) ^ σ.step) * ((-1 : ℝ) ^ σ.step) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h1 : σ.leftInvariantField Y ((σ.leftInvariantField X)^[σ.step] φ) =
      ((-1 : ℝ) ^ σ.step) • (((-1 : ℝ) ^ σ.step) •
        σ.leftInvariantField Y ((σ.leftInvariantField X)^[σ.step] φ)) := by
    rw [smul_smul, hsq, one_smul]
  rw [h1, eq_neg_of_add_eq_zero_right h0, smul_neg, neg_smul]

end Stratification

end B0206.Base
