module

public import B0189.TracialRank.Values
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Algebra.Star.Subalgebra

@[expose] public section

noncomputable section

namespace B0189

open scoped ComplexOrder InnerProductSpace
open UniformSpace Completion ContinuousLinearMap

structure TracialFunctional (D : Type) [Ring D] [StarRing D] [Algebra ℂ D] where
  toLinearMap : D →ₗ[ℂ] ℂ
  map_one : toLinearMap 1 = 1
  nonneg : ∀ a, 0 ≤ toLinearMap (star a * a)
  map_mul_comm : ∀ a b, toLinearMap (a * b) = toLinearMap (b * a)
  bounded : ∀ a, ∃ C : ℝ, ∀ b,
    (toLinearMap (star (a * b) * (a * b))).re ≤ C * (toLinearMap (star b * b)).re

section Polarization

variable {B : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

theorem star_I_smul (b : B) : star (Complex.I • b) = -(Complex.I • star b) := by
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul]

omit [StarRing B] [StarModule ℂ B] in
theorem I_smul_mul_I_smul (a b : B) :
    Complex.I • a * (Complex.I • b) = -(a * b) := by
  rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]

theorem star_add_I_smul_mul (T b : B) :
    star (T + Complex.I • b) * (T + Complex.I • b) =
      star T * T + Complex.I • (star T * b) - Complex.I • (star b * T) + star b * b := by
  rw [star_add, star_I_smul]
  simp only [add_mul, mul_add, neg_mul]
  rw [I_smul_mul_I_smul]
  simp only [mul_smul_comm, smul_mul_assoc]
  abel

theorem add_I_smul_mul_star (T b : B) :
    (T + Complex.I • b) * star (T + Complex.I • b) =
      T * star T - Complex.I • (T * star b) + Complex.I • (b * star T) + b * star b := by
  rw [star_add, star_I_smul]
  simp only [add_mul, mul_add, mul_neg]
  rw [I_smul_mul_I_smul]
  simp only [mul_smul_comm, smul_mul_assoc]
  abel

theorem map_mul_comm_of_map_star_mul_self (Ω : B →ₗ[ℂ] ℂ) (N : StarSubalgebra ℂ B)
    (h : ∀ x ∈ N, Ω (star x * x) = Ω (x * star x)) {a b : B} (ha : a ∈ N) (hb : b ∈ N) :
    Ω (a * b) = Ω (b * a) := by
  obtain ⟨T, hTN, rfl⟩ : ∃ T ∈ N, a = star T := ⟨star a, star_mem ha, (star_star a).symm⟩
  have h1 := h (T + b) (N.add_mem hTN hb)
  have h2 := h (T + Complex.I • b) (N.add_mem hTN (N.smul_mem hb _))
  have h3 := h T hTN
  have h4 := h b hb
  have e1 : star (T + b) * (T + b) = star T * T + star T * b + star b * T + star b * b := by
    simp only [star_add, add_mul, mul_add]
    abel
  have e2 : (T + b) * star (T + b) = T * star T + T * star b + b * star T + b * star b := by
    simp only [star_add, add_mul, mul_add]
    abel
  rw [e1, e2] at h1
  rw [star_add_I_smul_mul, add_I_smul_mul_star] at h2
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at h1 h2
  have h5 : Complex.I * (Ω (star T * b) - Ω (star b * T)) =
      Complex.I * (Ω (b * star T) - Ω (T * star b)) := by
    linear_combination h2 - h3 - h4
  have h6 := mul_left_cancel₀ Complex.I_ne_zero h5
  linear_combination (h1 - h3 - h4 + h6) / 2

end Polarization

namespace TracialFunctional

variable {D : Type} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
  (φ : TracialFunctional D)

theorem map_star (x : D) : φ.toLinearMap (star x) = starRingEnd ℂ (φ.toLinearMap x) := by
  have h1 := Complex.le_def.1 (φ.nonneg (1 + x))
  have h2 := Complex.le_def.1 (φ.nonneg (1 + Complex.I • x))
  have h3 := Complex.le_def.1 (φ.nonneg x)
  have e1 : star (1 + x) * (1 + x) = 1 + x + star x + star x * x := by
    simp only [star_add, star_one, add_mul, mul_add, one_mul, mul_one]
    abel
  rw [e1, map_add, map_add, map_add, φ.map_one] at h1
  rw [star_add_I_smul_mul] at h2
  simp only [star_one, one_mul, mul_one, map_add, map_sub, map_smul, φ.map_one] at h2
  apply Complex.ext
  · simp only [Complex.add_im, Complex.sub_im, Complex.zero_im, Complex.one_im, smul_eq_mul,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h2 h3
    simp only [Complex.conj_re]
    linarith [h2.2, h3.2]
  · simp only [Complex.add_im, Complex.zero_im, Complex.one_im] at h1 h3
    simp only [Complex.conj_im]
    linarith [h1.2, h3.2]

def PreGNS (_ : TracialFunctional D) : Type := D

instance : AddCommGroup φ.PreGNS := inferInstanceAs (AddCommGroup D)

instance : Module ℂ φ.PreGNS := inferInstanceAs (Module ℂ D)

def toPreGNS : D ≃ₗ[ℂ] φ.PreGNS := LinearEquiv.refl ℂ D

abbrev preInnerProductCore : PreInnerProductSpace.Core ℂ φ.PreGNS where
  inner a b := φ.toLinearMap (star (φ.toPreGNS.symm a) * φ.toPreGNS.symm b)
  conj_inner_symm a b := by
    rw [← φ.map_star, star_mul, star_star]
  re_inner_nonneg a := by
    simpa using (Complex.le_def.1 (φ.nonneg (φ.toPreGNS.symm a))).1
  add_left a b c := by simp [star_add, add_mul]
  smul_left a b r := by simp [star_smul]

instance : SeminormedAddCommGroup φ.PreGNS :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := φ.preInnerProductCore)

instance : InnerProductSpace ℂ φ.PreGNS := InnerProductSpace.ofCore φ.preInnerProductCore

theorem inner_toPreGNS (a b : D) :
    ⟪φ.toPreGNS a, φ.toPreGNS b⟫_ℂ = φ.toLinearMap (star a * b) := rfl

theorem norm_toPreGNS_sq (b : D) :
    ‖φ.toPreGNS b‖ ^ 2 = (φ.toLinearMap (star b * b)).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_toPreGNS, RCLike.re_to_complex]

theorem sqrt_bound {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ C * y ^ 2) :
    x ≤ Real.sqrt C * y := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (C * y ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt C * y := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hy]

theorem exists_norm_mul_left_le (a : D) : ∃ C, ∀ x : φ.PreGNS,
    ‖φ.toPreGNS (a * φ.toPreGNS.symm x)‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := φ.bounded a
  refine ⟨Real.sqrt C, fun x => sqrt_bound (norm_nonneg _) (norm_nonneg _) ?_⟩
  have h := hC (φ.toPreGNS.symm x)
  rw [← φ.norm_toPreGNS_sq, ← φ.norm_toPreGNS_sq, LinearEquiv.apply_symm_apply] at h
  exact h

omit [StarModule ℂ D] in
theorem map_star_mul_self_mul_right (y a : D) :
    φ.toLinearMap (star (y * a) * (y * a)) =
      φ.toLinearMap (star (star a * star y) * (star a * star y)) := by
  have e1 : star (y * a) * (y * a) = (star a * star y * y) * a := by
    simp [star_mul, mul_assoc]
  have e2 : a * (star a * star y * y) = (a * star a * star y) * y := by
    simp [mul_assoc]
  have e3 : star (star a * star y) * (star a * star y) = y * (a * star a * star y) := by
    simp [star_mul, mul_assoc]
  rw [e1, φ.map_mul_comm, e2, φ.map_mul_comm, ← e3]

theorem exists_norm_mul_right_le (a : D) : ∃ C, ∀ x : φ.PreGNS,
    ‖φ.toPreGNS (φ.toPreGNS.symm x * a)‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := φ.bounded (star a)
  refine ⟨Real.sqrt C, fun x => sqrt_bound (norm_nonneg _) (norm_nonneg _) ?_⟩
  have h := hC (star (φ.toPreGNS.symm x))
  rw [← φ.map_star_mul_self_mul_right, star_star, φ.map_mul_comm (φ.toPreGNS.symm x),
    ← φ.norm_toPreGNS_sq,
    ← φ.norm_toPreGNS_sq, LinearEquiv.apply_symm_apply] at h
  exact h

def leftMul (a : D) : φ.PreGNS →L[ℂ] φ.PreGNS :=
  (φ.toPreGNS.toLinearMap ∘ₗ LinearMap.mulLeft ℂ a ∘ₗ
    φ.toPreGNS.symm.toLinearMap).mkContinuousOfExistsBound (by
      obtain ⟨C, hC⟩ := φ.exists_norm_mul_left_le a
      exact ⟨C, fun x => hC x⟩)

def rightMul (a : D) : φ.PreGNS →L[ℂ] φ.PreGNS :=
  (φ.toPreGNS.toLinearMap ∘ₗ LinearMap.mulRight ℂ a ∘ₗ
    φ.toPreGNS.symm.toLinearMap).mkContinuousOfExistsBound (by
      obtain ⟨C, hC⟩ := φ.exists_norm_mul_right_le a
      exact ⟨C, fun x => hC x⟩)

theorem leftMul_apply (a b : D) : φ.leftMul a (φ.toPreGNS b) = φ.toPreGNS (a * b) := rfl

theorem rightMul_apply (a b : D) : φ.rightMul a (φ.toPreGNS b) = φ.toPreGNS (b * a) := rfl

abbrev GNS := Completion φ.PreGNS

def leftRep (a : D) : φ.GNS →L[ℂ] φ.GNS := (φ.leftMul a).completion

def rightRep (a : D) : φ.GNS →L[ℂ] φ.GNS := (φ.rightMul a).completion

def cyclicVector : φ.GNS := ((φ.toPreGNS 1 : φ.PreGNS) : φ.GNS)

theorem leftRep_coe (a b : D) :
    φ.leftRep a (φ.toPreGNS b) = ((φ.toPreGNS (a * b) : φ.PreGNS) : φ.GNS) := by
  rw [leftRep, completion_apply_coe, leftMul_apply]

theorem rightRep_coe (a b : D) :
    φ.rightRep a (φ.toPreGNS b) = ((φ.toPreGNS (b * a) : φ.PreGNS) : φ.GNS) := by
  rw [rightRep, completion_apply_coe, rightMul_apply]

omit [StarModule ℂ D] in
theorem exists_toPreGNS (x : φ.PreGNS) : ∃ b, x = φ.toPreGNS b :=
  ⟨φ.toPreGNS.symm x, (LinearEquiv.apply_symm_apply _ _).symm⟩

theorem ext_coe {T U : φ.GNS →L[ℂ] φ.GNS}
    (h : ∀ b : D, T (φ.toPreGNS b) = U (φ.toPreGNS b)) : T = U := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq T.continuous U.continuous
  | ih x =>
    rw [← φ.toPreGNS.apply_symm_apply x]
    generalize φ.toPreGNS.symm x = b
    exact h b

theorem leftRep_mul (a b : D) : φ.leftRep (a * b) = φ.leftRep a * φ.leftRep b :=
  φ.ext_coe fun c => by
    rw [mul_apply_eq_comp, leftRep_coe, leftRep_coe, leftRep_coe, mul_assoc]

theorem leftRep_one : φ.leftRep 1 = 1 :=
  φ.ext_coe fun c => by rw [leftRep_coe, one_mul, one_apply_eq_self]

theorem leftRep_mul_rightRep (a b : D) :
    φ.leftRep a * φ.rightRep b = φ.rightRep b * φ.leftRep a :=
  φ.ext_coe fun c => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, rightRep_coe, leftRep_coe,
      leftRep_coe, rightRep_coe, mul_assoc]

theorem leftRep_star (a : D) : φ.leftRep (star a) = star (φ.leftRep a) := by
  rw [star_eq_adjoint, eq_adjoint_iff]
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x y =>
    rw [← φ.toPreGNS.apply_symm_apply x]
    generalize φ.toPreGNS.symm x = b
    rw [← φ.toPreGNS.apply_symm_apply y]
    generalize φ.toPreGNS.symm y = c
    rw [leftRep_coe, leftRep_coe, inner_coe, inner_coe, inner_toPreGNS, inner_toPreGNS,
      star_mul, star_star, mul_assoc]

theorem rightRep_star (a : D) : φ.rightRep (star a) = star (φ.rightRep a) := by
  rw [star_eq_adjoint, eq_adjoint_iff]
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x y =>
    rw [← φ.toPreGNS.apply_symm_apply x]
    generalize φ.toPreGNS.symm x = b
    rw [← φ.toPreGNS.apply_symm_apply y]
    generalize φ.toPreGNS.symm y = c
    rw [rightRep_coe, rightRep_coe, inner_coe, inner_coe, inner_toPreGNS, inner_toPreGNS,
      star_mul, star_star, mul_assoc, φ.map_mul_comm a, mul_assoc]

theorem rightRep_cyclicVector (b : D) :
    φ.rightRep b φ.cyclicVector = ((φ.toPreGNS b : φ.PreGNS) : φ.GNS) := by
  rw [cyclicVector, rightRep_coe, one_mul]

theorem leftRep_cyclicVector (b : D) :
    φ.leftRep b φ.cyclicVector = ((φ.toPreGNS b : φ.PreGNS) : φ.GNS) := by
  rw [cyclicVector, leftRep_coe, mul_one]

theorem inner_cyclicVector_leftRep (a : D) :
    ⟪φ.cyclicVector, φ.leftRep a φ.cyclicVector⟫_ℂ = φ.toLinearMap a := by
  rw [leftRep_cyclicVector, cyclicVector, inner_coe, inner_toPreGNS, star_one, one_mul]

theorem inner_cyclicVector_self : ⟪φ.cyclicVector, φ.cyclicVector⟫_ℂ = 1 := by
  rw [cyclicVector, inner_coe, inner_toPreGNS, star_one, one_mul, φ.map_one]

def conjugationPre : φ.PreGNS →+ φ.PreGNS where
  toFun x := φ.toPreGNS (star (φ.toPreGNS.symm x))
  map_zero' := by simp
  map_add' x y := by simp [star_add]

omit [StarModule ℂ D] in
theorem conjugationPre_apply (b : D) :
    φ.conjugationPre (φ.toPreGNS b) = φ.toPreGNS (star b) := by
  simp [conjugationPre]

theorem isometry_conjugationPre : Isometry φ.conjugationPre := by
  refine AddMonoidHomClass.isometry_of_norm _ fun x => ?_
  rw [← φ.toPreGNS.apply_symm_apply x]
  generalize φ.toPreGNS.symm x = b
  rw [conjugationPre_apply]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [φ.norm_toPreGNS_sq, φ.norm_toPreGNS_sq, star_star, φ.map_mul_comm]

def conjugation : φ.GNS → φ.GNS := Completion.map φ.conjugationPre

theorem conjugation_coe (x : φ.PreGNS) :
    φ.conjugation x = ((φ.conjugationPre x : φ.PreGNS) : φ.GNS) :=
  Completion.map_coe φ.isometry_conjugationPre.uniformContinuous x

theorem continuous_conjugation : Continuous φ.conjugation := Completion.continuous_map

theorem norm_conjugation (η : φ.GNS) : ‖φ.conjugation η‖ = ‖η‖ := by
  induction η using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp φ.continuous_conjugation) continuous_norm
  | ih x =>
    rw [conjugation_coe, Completion.norm_coe, Completion.norm_coe,
      φ.isometry_conjugationPre.norm_map_of_map_zero (map_zero _)]

theorem inner_conjugation (η : φ.GNS) (b : D) :
    ⟪φ.conjugation η, ((φ.toPreGNS b : φ.PreGNS) : φ.GNS)⟫_ℂ =
      ⟪((φ.toPreGNS (star b) : φ.PreGNS) : φ.GNS), η⟫_ℂ := by
  induction η using Completion.induction_on with
  | hp =>
    exact isClosed_eq (Completion.Continuous.inner φ.continuous_conjugation continuous_const)
      (Completion.Continuous.inner continuous_const continuous_id)
  | ih x =>
    rw [← φ.toPreGNS.apply_symm_apply x]
    generalize φ.toPreGNS.symm x = a
    rw [conjugation_coe, conjugationPre_apply, inner_coe, inner_coe, inner_toPreGNS,
      inner_toPreGNS, star_star, star_star, φ.map_mul_comm]

theorem mul_rightRep_of_mem {T : φ.GNS →L[ℂ] φ.GNS}
    (hT : T ∈ StarSubalgebra.centralizer ℂ (Set.range φ.rightRep)) (b : D) :
    T * φ.rightRep b = φ.rightRep b * T :=
  ((StarSubalgebra.mem_centralizer_iff ℂ).1 hT _ ⟨b, rfl⟩).1.symm

theorem adjoint_cyclicVector {T : φ.GNS →L[ℂ] φ.GNS}
    (hT : T ∈ StarSubalgebra.centralizer ℂ (Set.range φ.rightRep)) :
    star T φ.cyclicVector = φ.conjugation (T φ.cyclicVector) := by
  refine ext_inner_right ℂ fun v => ?_
  induction v using Completion.induction_on with
  | hp =>
    exact isClosed_eq (by fun_prop)
        (Completion.Continuous.inner continuous_const continuous_id)
  | ih x =>
    rw [← φ.toPreGNS.apply_symm_apply x]
    generalize φ.toPreGNS.symm x = b
    rw [inner_conjugation, star_eq_adjoint, adjoint_inner_left, ← φ.rightRep_cyclicVector b,
      ← mul_apply_eq_comp T (φ.rightRep b), φ.mul_rightRep_of_mem hT,
      mul_apply_eq_comp,
      ← adjoint_inner_left (φ.rightRep b), ← star_eq_adjoint, ← rightRep_star,
      rightRep_cyclicVector]

def vectorFunctional (ξ : φ.GNS) : (φ.GNS →L[ℂ] φ.GNS) →ₗ[ℂ] ℂ where
  toFun T := ⟪ξ, T ξ⟫_ℂ
  map_add' T U := by rw [add_apply, inner_add_right]
  map_smul' c T := by
    rw [smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]

theorem vectorFunctional_star_mul_self {T : φ.GNS →L[ℂ] φ.GNS}
    (hT : T ∈ StarSubalgebra.centralizer ℂ (Set.range φ.rightRep)) :
    φ.vectorFunctional φ.cyclicVector (star T * T) =
      φ.vectorFunctional φ.cyclicVector (T * star T) := by
  change ⟪φ.cyclicVector, (star T * T) φ.cyclicVector⟫_ℂ =
    ⟪φ.cyclicVector, (T * star T) φ.cyclicVector⟫_ℂ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, star_eq_adjoint,
    adjoint_inner_right,
    ← adjoint_inner_left T (ContinuousLinearMap.adjoint T φ.cyclicVector) φ.cyclicVector,
    ← star_eq_adjoint, φ.adjoint_cyclicVector hT, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, norm_conjugation]

theorem inner_cyclicVector_mul_comm {T U : φ.GNS →L[ℂ] φ.GNS}
    (hT : T ∈ StarSubalgebra.centralizer ℂ (Set.range φ.rightRep))
    (hU : U ∈ StarSubalgebra.centralizer ℂ (Set.range φ.rightRep)) :
    ⟪φ.cyclicVector, (T * U) φ.cyclicVector⟫_ℂ = ⟪φ.cyclicVector, (U * T) φ.cyclicVector⟫_ℂ :=
  map_mul_comm_of_map_star_mul_self (φ.vectorFunctional φ.cyclicVector) _
    (fun _ hx => φ.vectorFunctional_star_mul_self hx) hT hU

theorem leftRep_mem_centralizer (a : D) :
    φ.leftRep a ∈ StarSubalgebra.centralizer ℂ (Set.range φ.rightRep) := by
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨b, rfl⟩
  refine ⟨(φ.leftRep_mul_rightRep a b).symm, ?_⟩
  rw [← rightRep_star]
  exact (φ.leftRep_mul_rightRep a (star b)).symm

end TracialFunctional

end B0189

end
