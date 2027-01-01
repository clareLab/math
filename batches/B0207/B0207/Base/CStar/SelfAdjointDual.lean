module

public import B0207.Base.Statements.Main
public import Mathlib.Analysis.CStarAlgebra.Unitization

@[expose] public section

namespace B0207

open ComplexConjugate

section Unitization

variable {A : Type*} [NonUnitalCStarAlgebra A]

theorem norm_snd_le_two_mul_norm (x : Unitization ℂ A) : ‖x.snd‖ ≤ 2 * ‖x‖ := by
  have h1 : ‖x.fst‖ ≤ ‖x‖ := by
    rw [Unitization.norm_eq_sup]
    exact le_sup_left
  have h2 : ‖algebraMap ℂ (A →L[ℂ] A) x.fst + ContinuousLinearMap.mul ℂ A x.snd‖ ≤ ‖x‖ := by
    rw [Unitization.norm_eq_sup]
    exact le_sup_right
  have h3 : ‖algebraMap ℂ (A →L[ℂ] A) x.fst‖ ≤ ‖x.fst‖ := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (norm_smul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
  calc ‖x.snd‖ = ‖ContinuousLinearMap.mul ℂ A x.snd‖ :=
        (ContinuousLinearMap.opNorm_mul_apply ℂ A x.snd).symm
    _ = ‖(algebraMap ℂ (A →L[ℂ] A) x.fst + ContinuousLinearMap.mul ℂ A x.snd) -
          algebraMap ℂ (A →L[ℂ] A) x.fst‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖algebraMap ℂ (A →L[ℂ] A) x.fst + ContinuousLinearMap.mul ℂ A x.snd‖ +
          ‖algebraMap ℂ (A →L[ℂ] A) x.fst‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖x‖ := add_le_add h2 (h3.trans h1)
    _ = 2 * ‖x‖ := by ring

noncomputable def unitizationSnd : Unitization ℂ A →L[ℂ] A :=
  LinearMap.mkContinuous (Unitization.sndHom ℂ ℂ A) 2 fun x => norm_snd_le_two_mul_norm x

noncomputable def unitizationDual (ℓ : StrongDual ℂ A) : StrongDual ℂ (Unitization ℂ A) :=
  ℓ.comp unitizationSnd

theorem unitizationDual_inr (ℓ : StrongDual ℂ A) (a : A) :
    unitizationDual ℓ (a : Unitization ℂ A) = ℓ a := by
  change ℓ (Unitization.inr a : Unitization ℂ A).snd = ℓ a
  rw [Unitization.snd_inr]

theorem unitizationDual_sub (ℓ ℓ' : StrongDual ℂ A) :
    unitizationDual (ℓ - ℓ') = unitizationDual ℓ - unitizationDual ℓ' :=
  ContinuousLinearMap.sub_comp _ _ _

theorem norm_unitizationDual_le (ℓ : StrongDual ℂ A) : ‖unitizationDual ℓ‖ ≤ 2 * ‖ℓ‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_two _)
    (norm_nonneg _)

theorem norm_le_norm_unitizationDual (ℓ : StrongDual ℂ A) : ‖ℓ‖ ≤ ‖unitizationDual ℓ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => ?_
  have h := (unitizationDual ℓ).le_opNorm (a : Unitization ℂ A)
  rwa [unitizationDual_inr, Unitization.norm_inr] at h

end Unitization

section SelfAdjoint

variable {B : Type*} [NonUnitalCStarAlgebra B]

noncomputable def selfAdjointDualLinear (ℓ : StrongDual ℂ B) : B × B →ₗ[ℂ] ℂ where
  toFun x := (ℓ x.1 + conj (ℓ (star x.1))) / 2 + (ℓ x.2 - conj (ℓ (star x.2))) / (2 * Complex.I)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, star_add]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, star_smul, smul_eq_mul, RingHom.id_apply,
      Complex.star_def, map_mul, Complex.conj_conj]
    ring

theorem norm_selfAdjointDualLinear_le (ℓ : StrongDual ℂ B) (x : B × B) :
    ‖selfAdjointDualLinear ℓ x‖ ≤ 2 * ‖ℓ‖ * ‖x‖ := by
  have hle : ∀ b : B, ‖b‖ ≤ ‖x‖ → ‖ℓ b‖ ≤ ‖ℓ‖ * ‖x‖ ∧ ‖conj (ℓ (star b))‖ ≤ ‖ℓ‖ * ‖x‖ := by
    intro b hb
    refine ⟨(ℓ.le_opNorm b).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)), ?_⟩
    rw [Complex.norm_conj]
    refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_star]
    exact hb
  obtain ⟨h1, h2⟩ := hle x.1 (norm_fst_le x)
  obtain ⟨h3, h4⟩ := hle x.2 (norm_snd_le x)
  have h2I : ‖(2 : ℂ) * Complex.I‖ = 2 := by
    rw [norm_mul, Complex.norm_I, mul_one]
    norm_num
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  change ‖(ℓ x.1 + conj (ℓ (star x.1))) / 2 + (ℓ x.2 - conj (ℓ (star x.2))) / (2 * Complex.I)‖ ≤ _
  calc _ ≤ ‖(ℓ x.1 + conj (ℓ (star x.1))) / 2‖ +
        ‖(ℓ x.2 - conj (ℓ (star x.2))) / (2 * Complex.I)‖ := norm_add_le _ _
    _ = ‖ℓ x.1 + conj (ℓ (star x.1))‖ / 2 + ‖ℓ x.2 - conj (ℓ (star x.2))‖ / 2 := by
        rw [norm_div, norm_div, h2n, h2I]
    _ ≤ (‖ℓ‖ * ‖x‖ + ‖ℓ‖ * ‖x‖) / 2 + (‖ℓ‖ * ‖x‖ + ‖ℓ‖ * ‖x‖) / 2 := by
        gcongr
        · exact (norm_add_le _ _).trans (add_le_add h1 h2)
        · exact (norm_sub_le _ _).trans (add_le_add h3 h4)
    _ = 2 * ‖ℓ‖ * ‖x‖ := by ring

noncomputable def selfAdjointDual (ℓ : StrongDual ℂ B) : StrongDual ℂ (B × B) :=
  LinearMap.mkContinuous (selfAdjointDualLinear ℓ) (2 * ‖ℓ‖) (norm_selfAdjointDualLinear_le ℓ)

theorem selfAdjointDual_apply (ℓ : StrongDual ℂ B) (x : B × B) :
    selfAdjointDual ℓ x =
      (ℓ x.1 + conj (ℓ (star x.1))) / 2 + (ℓ x.2 - conj (ℓ (star x.2))) / (2 * Complex.I) :=
  rfl

theorem selfAdjointDual_star (ℓ : StrongDual ℂ B) (x : B × B) :
    selfAdjointDual ℓ (star x) = conj (selfAdjointDual ℓ x) := by
  simp only [selfAdjointDual_apply, Prod.fst_star, Prod.snd_star, star_star, map_add, map_div₀,
    map_sub, Complex.conj_conj, map_mul, Complex.conj_I, map_ofNat]
  field_simp
  ring

theorem selfAdjointDual_sub (ℓ ℓ' : StrongDual ℂ B) :
    selfAdjointDual (ℓ - ℓ') = selfAdjointDual ℓ - selfAdjointDual ℓ' := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [selfAdjointDual_apply, sub_apply, map_sub]
  ring

theorem norm_selfAdjointDual_le (ℓ : StrongDual ℂ B) : ‖selfAdjointDual ℓ‖ ≤ 2 * ‖ℓ‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem selfAdjointDual_apply_I_smul (ℓ : StrongDual ℂ B) (b : B) :
    selfAdjointDual ℓ (b, Complex.I • b) = ℓ b := by
  simp only [selfAdjointDual_apply, map_smul, star_smul, smul_eq_mul, Complex.star_def,
    Complex.conj_I, map_mul, map_neg, neg_mul]
  field_simp
  ring

theorem norm_le_norm_selfAdjointDual (ℓ : StrongDual ℂ B) : ‖ℓ‖ ≤ ‖selfAdjointDual ℓ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b => ?_
  have h := (selfAdjointDual ℓ).le_opNorm (b, Complex.I • b)
  rwa [selfAdjointDual_apply_I_smul, Prod.norm_mk, norm_smul, Complex.norm_I, one_mul,
    max_self] at h

end SelfAdjoint

end B0207
