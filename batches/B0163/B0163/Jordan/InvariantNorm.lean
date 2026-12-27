module

public import B0163.Jordan.Packing
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace B0163

open Matrix Module

theorem card_le_of_separated_of_norm_le_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (s : Finset E) {R ε : ℝ} (hR : 0 ≤ R)
    (hε : 0 < ε) (hs : ∀ c ∈ s, ‖c‖ ≤ R) (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ε ≤ ‖c - d‖) :
    (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ (2 * finrank ℂ E) := by
  have := card_le_of_separated_of_norm_le s hR hε hs h
  rwa [finrank_real_of_complex] at this

variable {D : ℕ} (G : Subgroup (GL (Fin D) ℂ))

def InvariantNormSpace (_G : Subgroup (GL (Fin D) ℂ)) : Type := Fin D → ℂ

instance : AddCommGroup (InvariantNormSpace G) := inferInstanceAs (AddCommGroup (Fin D → ℂ))

instance : Module ℂ (InvariantNormSpace G) := inferInstanceAs (Module ℂ (Fin D → ℂ))

def coordinates : InvariantNormSpace G ≃ₗ[ℂ] (Fin D → ℂ) := LinearEquiv.refl ℂ (Fin D → ℂ)

instance : FiniteDimensional ℂ (InvariantNormSpace G) :=
  LinearEquiv.finiteDimensional (coordinates G).symm

theorem finrank_invariantNormSpace : finrank ℂ (InvariantNormSpace G) = D := by
  rw [(coordinates G).finrank_eq, Module.finrank_fin_fun]

def orbitMap : InvariantNormSpace G →ₗ[ℂ] (G → Fin D → ℂ) where
  toFun x g := ((g : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *ᵥ coordinates G x
  map_add' x y := by
    funext g
    rw [map_add, Matrix.mulVec_add]
    rfl
  map_smul' c x := by
    funext g
    rw [map_smul, Matrix.mulVec_smul]
    rfl

theorem orbitMap_apply (x : InvariantNormSpace G) (g : G) :
    orbitMap G x g = ((g : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *ᵥ coordinates G x :=
  rfl

theorem orbitMap_injective : Function.Injective (orbitMap G) := fun x y h => by
  have h1 := congrFun h 1
  rw [orbitMap_apply, orbitMap_apply, OneMemClass.coe_one, Units.val_one, Matrix.one_mulVec,
    Matrix.one_mulVec] at h1
  exact (coordinates G).injective h1

variable [Fintype G]

noncomputable instance : NormedAddCommGroup (InvariantNormSpace G) :=
  NormedAddCommGroup.induced _ _ (orbitMap G) (orbitMap_injective G)

noncomputable instance : NormedSpace ℂ (InvariantNormSpace G) :=
  NormedSpace.induced ℂ _ _ (orbitMap G)

theorem norm_invariantNormSpace (x : InvariantNormSpace G) : ‖x‖ = ‖orbitMap G x‖ :=
  rfl

theorem norm_comp_mul_right (f : G → Fin D → ℂ) (h : G) : ‖fun g => f (g * h)‖ = ‖f‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun g => norm_le_pi_norm f (g * h)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun g => ?_
    have := norm_le_pi_norm (fun g => f (g * h)) (g * h⁻¹)
    simpa using this

def groupOperator (h : G) : InvariantNormSpace G →ₗ[ℂ] InvariantNormSpace G :=
  (coordinates G).symm.toLinearMap ∘ₗ
    Matrix.toLin' ((h : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) ∘ₗ (coordinates G).toLinearMap

omit [Fintype ↥G] in
theorem coordinates_groupOperator (h : G) (x : InvariantNormSpace G) :
    coordinates G (groupOperator G h x) =
      ((h : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *ᵥ coordinates G x := by
  simp [groupOperator, Matrix.toLin'_apply]

omit [Fintype ↥G] in
theorem orbitMap_groupOperator (h : G) (x : InvariantNormSpace G) :
    orbitMap G (groupOperator G h x) = fun g => orbitMap G x (g * h) := by
  funext g
  rw [orbitMap_apply, orbitMap_apply, coordinates_groupOperator, Matrix.mulVec_mulVec,
    Subgroup.coe_mul, Units.val_mul]

theorem norm_groupOperator (h : G) (x : InvariantNormSpace G) :
    ‖groupOperator G h x‖ = ‖x‖ := by
  rw [norm_invariantNormSpace, norm_invariantNormSpace, orbitMap_groupOperator,
    norm_comp_mul_right]

noncomputable def groupCLM (h : G) : InvariantNormSpace G →L[ℂ] InvariantNormSpace G :=
  LinearMap.toContinuousLinearMap (groupOperator G h)

theorem groupCLM_apply (h : G) (x : InvariantNormSpace G) :
    groupCLM G h x = groupOperator G h x :=
  rfl

theorem norm_groupCLM_apply (h : G) (x : InvariantNormSpace G) : ‖groupCLM G h x‖ = ‖x‖ :=
  norm_groupOperator G h x

theorem groupCLM_mul (a b : G) : groupCLM G (a * b) = groupCLM G a * groupCLM G b := by
  ext x : 1
  apply (coordinates G).injective
  rw [mul_apply_eq_comp, groupCLM_apply, groupCLM_apply, groupCLM_apply,
    coordinates_groupOperator, coordinates_groupOperator, coordinates_groupOperator,
    Matrix.mulVec_mulVec, Subgroup.coe_mul, Units.val_mul]

theorem groupCLM_one : groupCLM G 1 = 1 := by
  ext x : 1
  apply (coordinates G).injective
  rw [groupCLM_apply, coordinates_groupOperator, OneMemClass.coe_one, Units.val_one,
    Matrix.one_mulVec, one_apply_eq_self]

theorem groupCLM_injective : Function.Injective (groupCLM G) := by
  intro a b hab
  apply Subtype.ext
  apply Units.ext
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  have := congrArg (fun T : InvariantNormSpace G →L[ℂ] InvariantNormSpace G =>
    coordinates G (T ((coordinates G).symm v))) hab
  simp only [groupCLM_apply, coordinates_groupOperator, LinearEquiv.apply_symm_apply] at this
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  exact this

theorem norm_groupCLM_le (h : G) : ‖groupCLM G h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [norm_groupCLM_apply, one_mul]

theorem norm_groupCLM_mul (h : G) (M : InvariantNormSpace G →L[ℂ] InvariantNormSpace G) :
    ‖groupCLM G h * M‖ = ‖M‖ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x => by
      rw [mul_apply_eq_comp, norm_groupCLM_apply]
      exact M.le_opNorm x
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
      have := (groupCLM G h * M).le_opNorm x
      rwa [mul_apply_eq_comp, norm_groupCLM_apply] at this

theorem norm_mul_groupCLM (h : G) (M : InvariantNormSpace G →L[ℂ] InvariantNormSpace G) :
    ‖M * groupCLM G h‖ = ‖M‖ := by
  apply le_antisymm
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg M) (norm_groupCLM_le G h))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have e : M x = (M * groupCLM G h) (groupCLM G h⁻¹ x) := by
      rw [mul_apply_eq_comp, ← mul_apply_eq_comp (groupCLM G h),
        ← groupCLM_mul, mul_inv_cancel, groupCLM_one, one_apply_eq_self]
    rw [e]
    have := (M * groupCLM G h).le_opNorm (groupCLM G h⁻¹ x)
    rwa [norm_groupCLM_apply] at this

theorem finrank_continuousLinearMap :
    finrank ℂ (InvariantNormSpace G →L[ℂ] InvariantNormSpace G) = D ^ 2 := by
  rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap,
    finrank_invariantNormSpace, sq]

end B0163
