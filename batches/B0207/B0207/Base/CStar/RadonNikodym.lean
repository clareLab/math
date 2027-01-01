module

public import B0207.Base.CStar.GNSOperators
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

namespace B0207

open scoped ComplexOrder InnerProductSpace ComplexConjugate
open UniformSpace ContinuousLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ρ : A →ₚ[ℂ] ℂ)

theorem map_nonneg_of_map_star_mul_self_nonneg (φ : A →ₗ[ℂ] ℂ)
    (h : ∀ a, 0 ≤ φ (star a * a)) {x : A} (hx : 0 ≤ x) : 0 ≤ φ x := by
  rw [StarOrderedRing.nonneg_iff] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨s, rfl⟩ := hz
    exact h s
  | zero => rw [map_zero]
  | add z w _ _ hz hw => rw [map_add]; exact add_nonneg hz hw

theorem norm_eq_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  conv_rhs => rw [Complex.eq_coe_norm_of_nonneg hz]
  rw [Complex.ofReal_re]

theorem norm_toPreGNS_sq (a : A) : ‖ρ.toPreGNS a‖ ^ 2 = (ρ (star a * a)).re := by
  rw [PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS,
    Real.sq_sqrt (re_map_star_mul_self_nonneg ρ a)]

theorem norm_map_star_mul_le_of_le (φ : A →ₗ[ℂ] ℂ) (hφ : ∀ a, 0 ≤ φ (star a * a)) {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ a, φ (star a * a) ≤ (c : ℂ) * ρ (star a * a)) (a b : A) :
    ‖φ (star a * b)‖ ≤ c * ‖ρ.toPreGNS a‖ * ‖ρ.toPreGNS b‖ := by
  have hcs : ‖φ (star a * b)‖ ≤ √‖φ (star a * a)‖ * √‖φ (star b * b)‖ :=
    PositiveLinearMap.norm_map_star_mul_le
      (PositiveLinearMap.mk₀ φ fun x hx => map_nonneg_of_map_star_mul_self_nonneg φ hφ hx) a b
  have hsq : ∀ x : A, ‖φ (star x * x)‖ ≤ c * ‖ρ.toPreGNS x‖ ^ 2 := fun x => by
    rw [norm_eq_re_of_nonneg (hφ x), norm_toPreGNS_sq]
    have h := (Complex.le_def.1 (hle x)).1
    rwa [Complex.re_ofReal_mul] at h
  refine hcs.trans ?_
  calc √‖φ (star a * a)‖ * √‖φ (star b * b)‖ ≤
        √(c * ‖ρ.toPreGNS a‖ ^ 2) * √(c * ‖ρ.toPreGNS b‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (hsq a)) (Real.sqrt_le_sqrt (hsq b))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = c * ‖ρ.toPreGNS a‖ * ‖ρ.toPreGNS b‖ := by
        rw [Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]
        linear_combination (‖ρ.toPreGNS a‖ * ‖ρ.toPreGNS b‖) * Real.mul_self_sqrt hc

theorem eq_of_inner_toGNS_left {K L : ρ.GNS →L[ℂ] ρ.GNS}
    (h : ∀ a b, ⟪K (toGNS ρ a), toGNS ρ b⟫_ℂ = ⟪L (toGNS ρ a), toGNS ρ b⟫_ℂ) : K = L :=
  eq_of_inner_toGNS ρ fun a b => by rw [← inner_conj_symm, h b a, inner_conj_symm]

variable (δ : A →ₗ[ℂ] ℂ) {C : ℝ}

noncomputable def gnsLeftFunctional
    (hδ : ∀ a b, ‖δ (star a * b)‖ ≤ C * ‖ρ.toPreGNS a‖ * ‖ρ.toPreGNS b‖) (b : A) :
    StrongDual ℂ ρ.PreGNS :=
  LinearMap.mkContinuous (δ ∘ₗ LinearMap.mulLeft ℂ (star b) ∘ₗ ρ.ofPreGNS.toLinearMap)
    (C * ‖ρ.toPreGNS b‖) fun y => hδ b (ρ.ofPreGNS y)

noncomputable def radonNikodymVector
    (hδ : ∀ a b, ‖δ (star a * b)‖ ≤ C * ‖ρ.toPreGNS a‖ * ‖ρ.toPreGNS b‖) (b : A) : ρ.GNS :=
  (InnerProductSpace.toDual ℂ ρ.GNS).symm (gnsLeftFunctional ρ δ hδ b).fromCompletion

variable (hδ : ∀ a b, ‖δ (star a * b)‖ ≤ C * ‖ρ.toPreGNS a‖ * ‖ρ.toPreGNS b‖)

theorem inner_radonNikodymVector (b : A) (z : ρ.PreGNS) :
    ⟪radonNikodymVector ρ δ hδ b, (z : ρ.GNS)⟫_ℂ = δ (star b * ρ.ofPreGNS z) := by
  rw [radonNikodymVector, InnerProductSpace.toDual_symm_apply, fromCompletion_apply_coe]
  rfl

theorem radonNikodymVector_add (b b' : A) :
    radonNikodymVector ρ δ hδ (b + b') =
      radonNikodymVector ρ δ hδ b + radonNikodymVector ρ δ hδ b' := by
  refine ext_inner_right ℂ fun z => ?_
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih z =>
    rw [inner_add_left, inner_radonNikodymVector, inner_radonNikodymVector,
      inner_radonNikodymVector, star_add, add_mul, map_add]

theorem radonNikodymVector_smul (t : ℂ) (b : A) :
    radonNikodymVector ρ δ hδ (t • b) = t • radonNikodymVector ρ δ hδ b := by
  refine ext_inner_right ℂ fun z => ?_
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih z =>
    rw [inner_smul_left, inner_radonNikodymVector, inner_radonNikodymVector, star_smul,
      smul_mul_assoc, map_smul, smul_eq_mul, starRingEnd_apply]

theorem norm_radonNikodymVector_le (hC : 0 ≤ C) (b : A) :
    ‖radonNikodymVector ρ δ hδ b‖ ≤ C * ‖ρ.toPreGNS b‖ := by
  rw [radonNikodymVector, LinearIsometryEquiv.norm_map]
  refine opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _)) fun z => ?_
  induction z using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih z =>
    rw [fromCompletion_apply_coe, Completion.norm_coe]
    exact hδ b (ρ.ofPreGNS z)

noncomputable def radonNikodym (hC : 0 ≤ C) : ρ.GNS →L[ℂ] ρ.GNS :=
  (LinearMap.mkContinuous
    { toFun := fun x => radonNikodymVector ρ δ hδ (ρ.ofPreGNS x)
      map_add' := fun x y => by simp only [map_add, radonNikodymVector_add]
      map_smul' := fun t x => by
        simp only [map_smul, radonNikodymVector_smul, RingHom.id_apply] }
    C fun x => norm_radonNikodymVector_le ρ δ hδ hC (ρ.ofPreGNS x)).fromCompletion

variable (hC : 0 ≤ C)

theorem radonNikodym_toGNS (b : A) :
    radonNikodym ρ δ hδ hC (toGNS ρ b) = radonNikodymVector ρ δ hδ b := by
  rw [radonNikodym, toGNS_apply, fromCompletion_apply_coe]
  rfl

theorem inner_radonNikodym_toGNS (b y : A) :
    ⟪radonNikodym ρ δ hδ hC (toGNS ρ b), toGNS ρ y⟫_ℂ = δ (star b * y) := by
  rw [radonNikodym_toGNS, toGNS_apply, inner_radonNikodymVector]
  rfl

theorem norm_radonNikodym_le : ‖radonNikodym ρ δ hδ hC‖ ≤ C := by
  refine opNorm_le_bound _ hC fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    rw [radonNikodym, fromCompletion_apply_coe, Completion.norm_coe]
    exact norm_radonNikodymVector_le ρ δ hδ hC (ρ.ofPreGNS x)

theorem commute_radonNikodym (c : A) :
    Commute (radonNikodym ρ δ hδ hC) (ρ.gnsStarAlgHom c) := by
  refine eq_of_inner_toGNS_left ρ fun b y => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, gnsStarAlgHom_toGNS, inner_radonNikodym_toGNS,
    inner_gnsStarAlgHom_left, gnsStarAlgHom_toGNS, inner_radonNikodym_toGNS, star_mul, mul_assoc]

theorem isSelfAdjoint_radonNikodym (hherm : ∀ a, δ (star a) = conj (δ a)) :
    IsSelfAdjoint (radonNikodym ρ δ hδ hC) := by
  rw [isSelfAdjoint_iff']
  refine eq_of_inner_toGNS_left ρ fun b y => ?_
  rw [adjoint_inner_left]
  conv_lhs => rw [← inner_conj_symm]
  rw [inner_radonNikodym_toGNS, inner_radonNikodym_toGNS, ← hherm, star_mul, star_star]

theorem nonneg_radonNikodym (hherm : ∀ a, δ (star a) = conj (δ a))
    (hpos : ∀ a, 0 ≤ δ (star a * a)) : 0 ≤ radonNikodym ρ δ hδ hC := by
  refine nonneg_iff_isPositive.2 ((isPositive_def').2
    ⟨isSelfAdjoint_radonNikodym ρ δ hδ hC hherm, fun x => ?_⟩)
  induction x using Completion.induction_on with
  | hp => exact isClosed_le continuous_const (radonNikodym ρ δ hδ hC).reApplyInnerSelf_continuous
  | ih x =>
    rw [reApplyInnerSelf_apply]
    have e : (x : ρ.GNS) = toGNS ρ (ρ.ofPreGNS x) := rfl
    rw [e, inner_radonNikodym_toGNS]
    simpa using (Complex.le_def.1 (hpos (ρ.ofPreGNS x))).1

theorem vectorFunctional_radonNikodym (hherm : ∀ a, δ (star a) = conj (δ a)) (a : A) :
    vectorFunctional ρ (radonNikodym ρ δ hδ hC) a = δ a := by
  rw [vectorFunctional_apply, gnsCyclicVector, ← inner_conj_symm, inner_radonNikodym_toGNS,
    mul_one, hherm, Complex.conj_conj]

variable {u : A} (hu : ‖u‖ ≤ 1) (hρ : ∀ b, ρ (b * u) = ρ (star u * b))

theorem inner_gnsRightMul_left (x y : ρ.GNS) :
    ⟪gnsRightMul ρ hu hρ x, y⟫_ℂ = ⟪x, gnsRightMul ρ hu hρ y⟫_ℂ := by
  rw [← adjoint_inner_right, (isSelfAdjoint_iff'.1 (isSelfAdjoint_gnsRightMul ρ hu hρ))]

theorem vectorFunctional_gnsRightMul_mul_radonNikodym (hherm : ∀ a, δ (star a) = conj (δ a))
    (a : A) :
    vectorFunctional ρ (gnsRightMul ρ hu hρ * radonNikodym ρ δ hδ hC) a = δ (star u * a) := by
  rw [vectorFunctional_apply, mul_apply_eq_comp, ← inner_gnsRightMul_left, gnsCyclicVector,
    gnsRightMul_toGNS, one_mul, ← inner_conj_symm, inner_radonNikodym_toGNS, ← hherm, star_mul,
    star_star]

theorem commute_radonNikodym_gnsRightMul (hδu : ∀ b, δ (b * u) = δ (star u * b)) :
    Commute (radonNikodym ρ δ hδ hC) (gnsRightMul ρ hu hρ) := by
  refine eq_of_inner_toGNS_left ρ fun b y => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, gnsRightMul_toGNS, inner_radonNikodym_toGNS,
    inner_gnsRightMul_left, gnsRightMul_toGNS, inner_radonNikodym_toGNS, star_mul, mul_assoc,
    ← hδu, mul_assoc]

end B0207
