module

public import B0207.Base.CStar.Contraction
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.Algebra.LinearMapCompletion

@[expose] public section

namespace B0207

open scoped ComplexOrder InnerProductSpace
open UniformSpace ContinuousLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ρ : A →ₚ[ℂ] ℂ)

theorem norm_toPreGNS_le (a : A) : ‖ρ.toPreGNS a‖ ≤ √(ρ 1).re * ‖a‖ := by
  rw [PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS]
  calc √(ρ (star a * a)).re ≤ √(‖a‖ ^ 2 * (ρ 1).re) :=
        Real.sqrt_le_sqrt (re_map_star_mul_self_le ρ a)
    _ = √(ρ 1).re * ‖a‖ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]

noncomputable def toGNS : A →L[ℂ] ρ.GNS :=
  (Completion.toComplL : ρ.PreGNS →L[ℂ] ρ.GNS).comp
    (ρ.toPreGNS.toLinearMap.mkContinuous (√(ρ 1).re) (norm_toPreGNS_le ρ))

theorem toGNS_apply (a : A) : toGNS ρ a = ((ρ.toPreGNS a : ρ.PreGNS) : ρ.GNS) := rfl

theorem inner_toGNS (a b : A) : ⟪toGNS ρ a, toGNS ρ b⟫_ℂ = ρ (star a * b) := by
  rw [toGNS_apply, toGNS_apply, Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
  rfl

theorem gnsStarAlgHom_toGNS (c a : A) : ρ.gnsStarAlgHom c (toGNS ρ a) = toGNS ρ (c * a) := by
  simp [toGNS_apply, PositiveLinearMap.ofPreGNS_toPreGNS]

theorem denseRange_toGNS : DenseRange (toGNS ρ) :=
  Completion.denseRange_coe.comp ρ.toPreGNS.surjective.denseRange (Completion.continuous_coe _)

theorem eq_of_inner_toGNS {K L : ρ.GNS →L[ℂ] ρ.GNS}
    (h : ∀ a b, ⟪toGNS ρ a, K (toGNS ρ b)⟫_ℂ = ⟪toGNS ρ a, L (toGNS ρ b)⟫_ℂ) : K = L := by
  have h1 : ∀ b, K (toGNS ρ b) = L (toGNS ρ b) := by
    intro b
    have h2 : (fun x => ⟪x, K (toGNS ρ b)⟫_ℂ) = fun x => ⟪x, L (toGNS ρ b)⟫_ℂ :=
      (denseRange_toGNS ρ).equalizer (by fun_prop) (by fun_prop) (funext fun a => h a b)
    have h3 := congrFun h2 (K (toGNS ρ b) - L (toGNS ρ b))
    beta_reduce at h3
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, h3, sub_self]
  exact DFunLike.coe_injective ((denseRange_toGNS ρ).equalizer K.continuous L.continuous
    (funext h1))

theorem eq_of_comp_toGNS {K L : ρ.GNS →L[ℂ] ρ.GNS} (h : ∀ a, K (toGNS ρ a) = L (toGNS ρ a)) :
    K = L :=
  eq_of_inner_toGNS ρ fun a b => by rw [h b]

theorem inner_gnsStarAlgHom_left (c : A) (x y : ρ.GNS) :
    ⟪ρ.gnsStarAlgHom c x, y⟫_ℂ = ⟪x, ρ.gnsStarAlgHom (star c) y⟫_ℂ := by
  rw [map_star, star_eq_adjoint, adjoint_inner_right]

noncomputable def gnsCyclicVector : ρ.GNS :=
  toGNS ρ 1

theorem gnsStarAlgHom_gnsCyclicVector (c : A) :
    ρ.gnsStarAlgHom c (gnsCyclicVector ρ) = toGNS ρ c := by
  rw [gnsCyclicVector, gnsStarAlgHom_toGNS, mul_one]

noncomputable def vectorFunctional (K : ρ.GNS →L[ℂ] ρ.GNS) : StrongDual ℂ A :=
  (innerSL ℂ (gnsCyclicVector ρ)).comp (K.comp (toGNS ρ))

theorem vectorFunctional_apply (K : ρ.GNS →L[ℂ] ρ.GNS) (a : A) :
    vectorFunctional ρ K a = ⟪gnsCyclicVector ρ, K (toGNS ρ a)⟫_ℂ := rfl

theorem vectorFunctional_add (K L : ρ.GNS →L[ℂ] ρ.GNS) :
    vectorFunctional ρ (K + L) = vectorFunctional ρ K + vectorFunctional ρ L := by
  ext a
  simp [vectorFunctional_apply, inner_add_right]

theorem vectorFunctional_sub (K L : ρ.GNS →L[ℂ] ρ.GNS) :
    vectorFunctional ρ (K - L) = vectorFunctional ρ K - vectorFunctional ρ L := by
  ext a
  simp [vectorFunctional_apply, inner_sub_right]

theorem vectorFunctional_smul (t : ℂ) (K : ρ.GNS →L[ℂ] ρ.GNS) :
    vectorFunctional ρ (t • K) = t • vectorFunctional ρ K := by
  ext a
  simp [vectorFunctional_apply, inner_smul_right]

theorem vectorFunctional_one_apply (a : A) : vectorFunctional ρ 1 a = ρ a := by
  rw [vectorFunctional_apply, one_apply_eq_self, gnsCyclicVector, inner_toGNS, star_one, one_mul]

variable {ρ}

theorem inner_toGNS_eq_vectorFunctional {K : ρ.GNS →L[ℂ] ρ.GNS}
    (hK : ∀ c, Commute K (ρ.gnsStarAlgHom c)) (a b : A) :
    ⟪toGNS ρ a, K (toGNS ρ b)⟫_ℂ = vectorFunctional ρ K (star a * b) := by
  rw [vectorFunctional_apply, ← gnsStarAlgHom_toGNS, ← mul_apply_eq_comp, (hK (star a)).eq,
    mul_apply_eq_comp, ← inner_gnsStarAlgHom_left, gnsStarAlgHom_gnsCyclicVector]

theorem eq_of_vectorFunctional_eq {K L : ρ.GNS →L[ℂ] ρ.GNS}
    (hK : ∀ c, Commute K (ρ.gnsStarAlgHom c)) (hL : ∀ c, Commute L (ρ.gnsStarAlgHom c))
    (h : vectorFunctional ρ K = vectorFunctional ρ L) : K = L :=
  eq_of_inner_toGNS ρ fun a b => by
    rw [inner_toGNS_eq_vectorFunctional hK, inner_toGNS_eq_vectorFunctional hL, h]

theorem vectorFunctional_star_mul_self_nonneg {K : ρ.GNS →L[ℂ] ρ.GNS}
    (hK : ∀ c, Commute K (ρ.gnsStarAlgHom c)) (hK0 : 0 ≤ K) (a : A) :
    0 ≤ vectorFunctional ρ K (star a * a) := by
  rw [← inner_toGNS_eq_vectorFunctional hK]
  exact (nonneg_iff_isPositive.1 hK0).inner_nonneg_right _

theorem monotone_vectorFunctional {K : ρ.GNS →L[ℂ] ρ.GNS}
    (hK : ∀ c, Commute K (ρ.gnsStarAlgHom c)) (hK0 : 0 ≤ K) :
    Monotone (vectorFunctional ρ K) := by
  intro x y hxy
  obtain ⟨p, hp, rfl⟩ := (StarOrderedRing.le_iff x y).1 hxy
  rw [map_add, le_add_iff_nonneg_right]
  clear hxy
  induction hp using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨s, rfl⟩ := hz
    exact vectorFunctional_star_mul_self_nonneg hK hK0 s
  | zero => rw [map_zero]
  | add z w _ _ hz hw => rw [map_add]; exact add_nonneg hz hw

theorem norm_vectorFunctional_of_nonneg {K : ρ.GNS →L[ℂ] ρ.GNS}
    (hK : ∀ c, Commute K (ρ.gnsStarAlgHom c)) (hK0 : 0 ≤ K) :
    ‖vectorFunctional ρ K‖ = (⟪gnsCyclicVector ρ, K (gnsCyclicVector ρ)⟫_ℂ).re := by
  have h := monotone_iff_opNorm_eq_map_one.1 (monotone_vectorFunctional hK hK0)
  rw [vectorFunctional_apply, ← gnsCyclicVector] at h
  rw [← h, Complex.ofReal_re]

theorem norm_vectorFunctional_le {K K₀ : ρ.GNS →L[ℂ] ρ.GNS}
    (hK : ∀ c, Commute K (ρ.gnsStarAlgHom c)) (hK₀ : ∀ c, Commute K₀ (ρ.gnsStarAlgHom c))
    (h1 : -K₀ ≤ K) (h2 : K ≤ K₀) :
    ‖vectorFunctional ρ K‖ ≤ (⟪gnsCyclicVector ρ, K₀ (gnsCyclicVector ρ)⟫_ℂ).re := by
  have hp : 0 ≤ K₀ + K := by
    rw [← sub_nonneg, sub_neg_eq_add, add_comm] at h1
    exact h1
  have hm : 0 ≤ K₀ - K := sub_nonneg.2 h2
  have hcp : ∀ c, Commute (K₀ + K) (ρ.gnsStarAlgHom c) := fun c => (hK₀ c).add_left (hK c)
  have hcm : ∀ c, Commute (K₀ - K) (ρ.gnsStarAlgHom c) := fun c => (hK₀ c).sub_left (hK c)
  have e : vectorFunctional ρ K =
      (1 / 2 : ℂ) • (vectorFunctional ρ (K₀ + K) - vectorFunctional ρ (K₀ - K)) := by
    rw [vectorFunctional_add, vectorFunctional_sub]
    ext a
    simp only [_root_.smul_apply, sub_apply, add_apply, smul_eq_mul]
    ring
  rw [e, norm_smul, norm_div, norm_one, Complex.norm_two]
  calc 1 / 2 * ‖vectorFunctional ρ (K₀ + K) - vectorFunctional ρ (K₀ - K)‖ ≤
        1 / 2 * (‖vectorFunctional ρ (K₀ + K)‖ + ‖vectorFunctional ρ (K₀ - K)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ = (⟪gnsCyclicVector ρ, K₀ (gnsCyclicVector ρ)⟫_ℂ).re := by
        rw [norm_vectorFunctional_of_nonneg hcp hp, norm_vectorFunctional_of_nonneg hcm hm,
          add_apply, sub_apply, inner_add_right, inner_sub_right, Complex.add_re,
          Complex.sub_re]
        ring

variable (ρ)

theorem norm_toPreGNS_mul_le {u : A} (hu : ‖u‖ ≤ 1) (hρ : ∀ b, ρ (b * u) = ρ (star u * b))
    (x : ρ.PreGNS) : ‖ρ.toPreGNS (ρ.ofPreGNS x * u)‖ ≤ 1 * ‖x‖ := by
  rw [one_mul, PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.preGNS_norm_def,
    PositiveLinearMap.ofPreGNS_toPreGNS]
  exact Real.sqrt_le_sqrt (Complex.le_def.1 (map_star_mul_le_of_commute ρ hu hρ _)).1

noncomputable def gnsRightMul {u : A} (hu : ‖u‖ ≤ 1) (hρ : ∀ b, ρ (b * u) = ρ (star u * b)) :
    ρ.GNS →L[ℂ] ρ.GNS :=
  (LinearMap.mkContinuous
    (ρ.toPreGNS.toLinearMap ∘ₗ LinearMap.mulRight ℂ u ∘ₗ ρ.ofPreGNS.toLinearMap) 1
    (norm_toPreGNS_mul_le ρ hu hρ)).completion

variable {u : A} (hu : ‖u‖ ≤ 1) (hρ : ∀ b, ρ (b * u) = ρ (star u * b))

theorem gnsRightMul_toGNS (a : A) : gnsRightMul ρ hu hρ (toGNS ρ a) = toGNS ρ (a * u) := by
  rw [gnsRightMul, toGNS_apply, completion_apply_coe]
  rfl

theorem norm_gnsRightMul_le : ‖gnsRightMul ρ hu hρ‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    rw [gnsRightMul, completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact norm_toPreGNS_mul_le ρ hu hρ x

theorem commute_gnsRightMul (c : A) : Commute (gnsRightMul ρ hu hρ) (ρ.gnsStarAlgHom c) := by
  refine eq_of_comp_toGNS ρ fun a => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, gnsStarAlgHom_toGNS, gnsRightMul_toGNS,
    gnsRightMul_toGNS, gnsStarAlgHom_toGNS, mul_assoc]

theorem isSelfAdjoint_gnsRightMul : IsSelfAdjoint (gnsRightMul ρ hu hρ) := by
  rw [isSelfAdjoint_iff', eq_comm]
  refine eq_of_inner_toGNS ρ fun a b => ?_
  rw [adjoint_inner_right, gnsRightMul_toGNS, gnsRightMul_toGNS, inner_toGNS, inner_toGNS,
    star_mul, mul_assoc, ← hρ, mul_assoc]

end B0207
