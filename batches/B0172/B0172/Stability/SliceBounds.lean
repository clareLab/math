module

public import B0172.Stability.MarginConsequence
public import B0172.Stability.SliceCorrelation
public import B0172.Propeller.Duality
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))
local notation "γ₂" => stdGaussian (EuclideanSpace ℝ (Fin 2))

noncomputable def normWeightedSliceMass (u v : EuclideanSpace ℝ (Fin n))
    (T : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, T.indicator 1 (orthogonalSum u v (x, y)) * (1 + ‖y‖) ∂γ₂

theorem propellerMargin_eq_of_inner_eq {m : ℕ} {u v x : EuclideanSpace ℝ (Fin n)}
    {u' v' x' : EuclideanSpace ℝ (Fin m)} (h1 : ⟪u, x⟫ = ⟪u', x'⟫) (h2 : ⟪v, x⟫ = ⟪v', x'⟫) :
    propellerMargin u v x = propellerMargin u' v' x' := by
  simp only [propellerMargin, propellerPoint, inner_add_left, real_inner_smul_left, h1, h2]

theorem planeNormSq_eq_of_inner_eq {m : ℕ} {u v x : EuclideanSpace ℝ (Fin n)}
    {u' v' x' : EuclideanSpace ℝ (Fin m)} (h1 : ⟪u, x⟫ = ⟪u', x'⟫) (h2 : ⟪v, x⟫ = ⟪v', x'⟫) :
    planeNormSq u v x = planeNormSq u' v' x' := by
  simp only [planeNormSq, h1, h2]

theorem planeNormSq_basisFun (y : EuclideanSpace ℝ (Fin 2)) :
    planeNormSq (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 1) y =
      ‖y‖ ^ 2 := by
  rw [planeNormSq, EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem one_add_le_exp_mul {r R : ℝ} (_hr : 0 ≤ r) (hR : R ^ 2 < r ^ 2) :
    1 + r ≤ 5 * exp (-(4 / 255 * R ^ 2)) * exp (8 / 255 * r ^ 2) := by
  have e : exp (-(4 / 255 * R ^ 2)) * exp (8 / 255 * r ^ 2) =
      exp (4 / 255 * (r ^ 2 - R ^ 2)) * exp (4 / 255 * r ^ 2) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  have h1 : 1 ≤ exp (4 / 255 * (r ^ 2 - R ^ 2)) := one_le_exp (by nlinarith)
  have h2 : 4 / 255 * r ^ 2 + 1 ≤ exp (4 / 255 * r ^ 2) := add_one_le_exp _
  have h3 : 0 ≤ exp (4 / 255 * r ^ 2) := (exp_pos _).le
  rw [mul_assoc, e]
  nlinarith [sq_nonneg (r - 255 / 40)]

theorem sum_measureReal_le_of_ae {s : Finset (Fin k)} {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ m, MeasurableSet (S m)) {F : Set (EuclideanSpace ℝ (Fin n))} (hF : MeasurableSet F)
    (h : ∀ᵐ x ∂γ, ∑ m ∈ s, (S m).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ≤
      F.indicator 1 x) :
    ∑ m ∈ s, (γ).real (S m) ≤ (γ).real F := by
  rw [← integral_indicator_one hF, Finset.sum_congr rfl fun m _ ↦
    (integral_indicator_one (hS m)).symm, ← integral_finsetSum _ fun m _ ↦
      (linearGrowth_indicator (hS m)).integrable]
  exact integral_mono_ae (integrable_finsetSum _ fun m _ ↦
    (linearGrowth_indicator (hS m)).integrable) (linearGrowth_indicator hF).integrable h

theorem ae_sum_indicator_le_of_subset {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hS : ∀ m, S m ⊆ A m ∩ F) :
    ∀ᵐ x ∂γ, ∑ m, (S m).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ≤ F.indicator 1 x := by
  filter_upwards [hA.2] with x hx
  obtain ⟨a, -, hu⟩ := hx
  rw [Finset.sum_eq_single a]
  · by_cases hx : x ∈ S a
    · rw [indicator_of_mem hx, indicator_of_mem (hS a hx).2]
    · rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · intro m _ hm
    rw [indicator_of_notMem fun hx ↦ hm (hu m (hS m hx).1)]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem sum_sq_le_sq_sum {s : Finset (Fin k)} {f : Fin k → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ∑ m ∈ s, f m ^ 2 ≤ (∑ m ∈ s, f m) ^ 2 := by
  rw [sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ ↦ hf i) hm) (hf m)

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

theorem propellerMargin_orthogonalSum (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin 2)) :
    propellerMargin u v (orthogonalSum u v (x, y)) =
      propellerMargin (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) y :=
  propellerMargin_eq_of_inner_eq
    (by rw [inner_orthogonalSum_left hu huv, EuclideanSpace.basisFun_inner])
    (by rw [inner_orthogonalSum_right hv huv, EuclideanSpace.basisFun_inner])

theorem planeNormSq_orthogonalSum (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin 2)) :
    planeNormSq u v (orthogonalSum u v (x, y)) =
      planeNormSq (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) y :=
  planeNormSq_eq_of_inner_eq
    (by rw [inner_orthogonalSum_left hu huv, EuclideanSpace.basisFun_inner])
    (by rw [inner_orthogonalSum_right hv huv, EuclideanSpace.basisFun_inner])

theorem integral_weightedSliceMass_sq_le {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : MeasurableSet M) {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Integrable ℓ γ)
    (hℓ0 : ∀ᵐ x ∂γ, 0 ≤ ℓ x) {κ c β : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hcc : 2 * β + c ≤ 1 / 8)
    (hlow : ∀ᵐ x ∂γ, x ∈ M →
      κ * propellerMargin u v x * exp (-c * planeNormSq u v x) ≤ ℓ x) :
    ∫ x, weightedSliceMass u v M β x ^ 2 ∂γ ≤ 63 / κ * ∫ x, ℓ x ∂γ := by
  have ho := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have he : ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫ = 0 :=
    ho.2 (by decide)
  have hsl := integrable_slices hu hv huv hℓ
  have hae := ae_slices hu hv huv (hℓ0.and hlow)
  have hint := hsl.prod_right_ae
  have hpt : ∀ᵐ x ∂γ, weightedSliceMass u v M β x ^ 2 ≤
      63 / κ * ∫ y, ℓ (orthogonalSum u v (x, y)) ∂γ₂ := by
    filter_upwards [hae, hint] with x hx hix
    have hS : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | orthogonalSum u v (x, y) ∈ M} :=
      hM.preimage ((measurable_orthogonalSum u v).comp (measurable_const.prodMk measurable_id))
    have key := sq_setIntegral_exp_le (ho.1 0) (ho.1 1) he hS hix (hx.mono fun y hy ↦ hy.1) hκ
      hc hβ hcc (hx.mono fun y hy hyS ↦ by
        rw [← propellerMargin_orthogonalSum hu hv huv x y,
          ← planeNormSq_orthogonalSum hu hv huv x y]
        exact hy.2 hyS)
    have hm : weightedSliceMass u v M β x = ∫ y in {y : EuclideanSpace ℝ (Fin 2) |
        orthogonalSum u v (x, y) ∈ M}, exp (β * planeNormSq (EuclideanSpace.basisFun (Fin 2) ℝ 0)
          (EuclideanSpace.basisFun (Fin 2) ℝ 1) y) ∂γ₂ := by
      rw [← integral_indicator hS, weightedSliceMass]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      beta_reduce
      by_cases hy : orthogonalSum u v (x, y) ∈ M
      · rw [indicator_of_mem (show y ∈ {y : EuclideanSpace ℝ (Fin 2) |
          orthogonalSum u v (x, y) ∈ M} from hy), indicator_of_mem hy, Pi.one_apply, one_mul,
          planeNormSq_basisFun]
      · rw [indicator_of_notMem (show y ∉ {y : EuclideanSpace ℝ (Fin 2) |
          orthogonalSum u v (x, y) ∈ M} from hy), indicator_of_notMem hy, zero_mul]
    rw [hm]
    exact key
  have hB := weightedSliceMass_le (u := u) (v := v) M (β := β) (by linarith)
  have hsq : Integrable (fun x ↦ weightedSliceMass u v M β x ^ 2) γ := by
    refine (integrable_const ((((√(1 - 2 * β)) ^ 2)⁻¹) ^ 2)).mono'
      ((measurable_weightedSliceMass (u := u) (v := v) hM β).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (weightedSliceMass_nonneg (u := u) (v := v) M β x) (hB x) 2
  calc ∫ x, weightedSliceMass u v M β x ^ 2 ∂γ ≤
      ∫ x, 63 / κ * ∫ y, ℓ (orthogonalSum u v (x, y)) ∂γ₂ ∂γ :=
        integral_mono_ae hsq (hsl.integral_prod_left.const_mul _) hpt
    _ = 63 / κ * ∫ x, ℓ x ∂γ := by
        rw [integral_const_mul, integral_eq_integral_slices hu hv huv hℓ]

omit hu hv huv in
theorem measurable_normWeightedSliceMass {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : MeasurableSet T) : Measurable (normWeightedSliceMass u v T) := by
  have h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2) ↦
      T.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v p) * (1 + ‖p.2‖)) :=
    (((measurable_one.indicator hT).comp (measurable_orthogonalSum u v)).mul
      (Continuous.measurable (by fun_prop))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

omit hu hv huv in
theorem integrable_one_add_norm :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y‖) γ₂ :=
  (integrable_const 1).add integrable_norm_stdGaussian

omit hu hv huv in
theorem integrable_indicator_mul_one_add_norm (T : Set (EuclideanSpace ℝ (Fin n)))
    (hT : MeasurableSet T) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      T.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x, y)) *
        (1 + ‖y‖)) γ₂ := by
  refine integrable_one_add_norm.mono' (((measurable_one.indicator hT).comp
    ((measurable_orthogonalSum u v).comp (measurable_const.prodMk measurable_id))).mul
      (Continuous.measurable (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have h0 : 0 ≤ 1 + ‖y‖ := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  by_cases hy : orthogonalSum u v (x, y) ∈ T <;> simp [hy, h0]

omit hu hv huv in
theorem normWeightedSliceMass_nonneg (T : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ normWeightedSliceMass u v T x :=
  integral_nonneg fun y ↦ mul_nonneg (by
    by_cases hy : orthogonalSum u v (x, y) ∈ T <;> simp [hy]) (by positivity)

omit hu hv huv in
theorem normWeightedSliceMass_le {T : Set (EuclideanSpace ℝ (Fin n))} (hT : MeasurableSet T)
    (x : EuclideanSpace ℝ (Fin n)) :
    normWeightedSliceMass u v T x ≤ ∫ y, (1 + ‖y‖) ∂γ₂ := by
  refine integral_mono (integrable_indicator_mul_one_add_norm T hT x) integrable_one_add_norm
    fun y ↦ ?_
  have h0 : 0 ≤ 1 + ‖y‖ := by positivity
  by_cases hy : orthogonalSum u v (x, y) ∈ T <;> simp [hy, h0]

omit hu hv huv in
theorem integrable_normWeightedSliceMass_sq {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : MeasurableSet T) : Integrable (fun x ↦ normWeightedSliceMass u v T x ^ 2) γ := by
  refine (integrable_const ((∫ y, (1 + ‖y‖) ∂γ₂) ^ 2)).mono'
    ((measurable_normWeightedSliceMass (u := u) (v := v) hT).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (normWeightedSliceMass_nonneg T x) (normWeightedSliceMass_le hT x) 2

theorem norm_moment_sq_le_slices {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    ‖moment S‖ ^ 2 ≤ 4 * ∫ x, normWeightedSliceMass u v S x ^ 2 ∂γ := by
  obtain ⟨z, hz⟩ : ∃ z, z = moment S := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = complementProjection u v z := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : EuclideanSpace ℝ (Fin 2), ζ = WithLp.toLp 2 ![⟪u, z⟫, ⟪v, z⟫] :=
    ⟨_, rfl⟩
  have h2 := norm_complementProjection_sq hu hv huv z
  have h3 := norm_toLp_two_sq ⟪u, z⟫ ⟪v, z⟫
  rw [← hP] at h2
  rw [← hζ] at h3
  have hζz : ‖ζ‖ ≤ ‖z‖ := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, h3]
    nlinarith [sq_nonneg ‖P‖]
  have hPz : ‖P‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [h2]
    nlinarith [sq_nonneg ⟪u, z⟫, sq_nonneg ⟪v, z⟫]
  have hmS : Measurable (S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    measurable_one.indicator hS
  have hf : Integrable (fun x ↦ S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪z, x⟫) γ := by
    refine (integrable_inner_stdGaussian z).norm.mono'
      (hmS.mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ S <;> simp [hx]
  have h1 : ‖z‖ ^ 2 = ∫ x, S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪z, x⟫ ∂γ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hz]
    rw [inner_moment, ← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ S <;> simp [hx]
  have hsl := integral_eq_integral_slices hu hv huv hf
  have hiL : Integrable (fun x ↦ ∫ y, S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
      (orthogonalSum u v (x, y)) * ⟪z, orthogonalSum u v (x, y)⟫ ∂γ₂) γ :=
    (integrable_slices hu hv huv hf).integral_prod_left
  have hint := (integrable_slices hu hv huv hf).prod_right_ae
  have hpt : ∀ᵐ x ∂γ, ∫ y, S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
      (orthogonalSum u v (x, y)) * ⟪z, orthogonalSum u v (x, y)⟫ ∂γ₂ ≤
      2 * normWeightedSliceMass u v S x ^ 2 + (⟪P, x⟫ ^ 2 + ‖z‖ ^ 2) / 4 := by
    filter_upwards [hint] with x hx
    have hle : ∀ y, S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x, y)) *
        ⟪z, orthogonalSum u v (x, y)⟫ ≤ (|⟪P, x⟫| + ‖z‖) *
          (S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x, y)) *
            (1 + ‖y‖)) := by
      intro y
      have e : ⟪z, orthogonalSum u v (x, y)⟫ = ⟪P, x⟫ + ⟪y, ζ⟫ := by
        rw [real_inner_comm, inner_orthogonalSum (u := u) (v := v), hP, hζ, real_inner_comm]
      have hy : ⟪y, ζ⟫ ≤ ‖y‖ * ‖z‖ :=
        (real_inner_le_norm y ζ).trans (mul_le_mul_of_nonneg_left hζz (norm_nonneg y))
      by_cases hxS : orthogonalSum u v (x, y) ∈ S
      · rw [indicator_of_mem hxS, Pi.one_apply, one_mul, one_mul, e]
        nlinarith [le_abs_self ⟪P, x⟫, abs_nonneg ⟪P, x⟫, norm_nonneg y, norm_nonneg z,
          mul_nonneg (abs_nonneg ⟪P, x⟫) (norm_nonneg y)]
      · rw [indicator_of_notMem hxS, zero_mul, zero_mul, mul_zero]
    calc ∫ y, S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x, y)) *
          ⟪z, orthogonalSum u v (x, y)⟫ ∂γ₂ ≤
        ∫ y, (|⟪P, x⟫| + ‖z‖) * (S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
          (orthogonalSum u v (x, y)) * (1 + ‖y‖)) ∂γ₂ :=
          integral_mono hx ((integrable_indicator_mul_one_add_norm S hS x).const_mul _) hle
      _ = (|⟪P, x⟫| + ‖z‖) * normWeightedSliceMass u v S x := by
          rw [integral_const_mul]; rfl
      _ ≤ 2 * normWeightedSliceMass u v S x ^ 2 + (⟪P, x⟫ ^ 2 + ‖z‖ ^ 2) / 4 := by
          nlinarith [sq_nonneg (4 * normWeightedSliceMass u v S x - (|⟪P, x⟫| + ‖z‖)),
            sq_abs ⟪P, x⟫, sq_nonneg (|⟪P, x⟫| - ‖z‖)]
  have hPint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P, x⟫ ^ 2) γ :=
    (memLp_inner_stdGaussian P 2 (by simp)).integrable_sq
  have hPval : ∫ x, ⟪P, x⟫ ^ 2 ∂γ = ‖P‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← integral_inner_mul_inner_stdGaussian]
    simp_rw [sq]
  have hW := integrable_normWeightedSliceMass_sq (u := u) (v := v) hS
  have hI1 : Integrable (fun x ↦ 2 * normWeightedSliceMass u v S x ^ 2) γ := hW.const_mul 2
  have hI3 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P, x⟫ ^ 2 + ‖z‖ ^ 2) γ :=
    hPint.add (integrable_const _)
  have hI2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (⟪P, x⟫ ^ 2 + ‖z‖ ^ 2) / 4) γ :=
    hI3.div_const 4
  have hR : Integrable (fun x ↦ 2 * normWeightedSliceMass u v S x ^ 2 +
      (⟪P, x⟫ ^ 2 + ‖z‖ ^ 2) / 4) γ := hI1.add hI2
  have hcalc : ∫ x, (2 * normWeightedSliceMass u v S x ^ 2 + (⟪P, x⟫ ^ 2 + ‖z‖ ^ 2) / 4) ∂γ =
      2 * ∫ x, normWeightedSliceMass u v S x ^ 2 ∂γ + (‖P‖ ^ 2 + ‖z‖ ^ 2) / 4 := by
    rw [integral_add hI1 hI2, integral_const_mul, integral_div,
      integral_add hPint (integrable_const _), hPval]
    simp
  have hmono := integral_mono_ae hiL hR hpt
  rw [hcalc, ← hsl, ← h1] at hmono
  rw [← hz]
  linarith

theorem sum_norm_moment_sq_le_slices {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ m, MeasurableSet (S m)) {F : Set (EuclideanSpace ℝ (Fin n))} (hF : MeasurableSet F)
    (hSF : ∀ᵐ x ∂γ, ∑ m, (S m).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ≤
      F.indicator 1 x) :
    ∑ m, ‖moment (S m)‖ ^ 2 ≤ 4 * ∫ x, normWeightedSliceMass u v F x ^ 2 ∂γ := by
  have hsum : ∀ᵐ x ∂γ, ∑ m, normWeightedSliceMass u v (S m) x ≤
      normWeightedSliceMass u v F x := by
    filter_upwards [ae_slices hu hv huv hSF] with x hx
    unfold normWeightedSliceMass
    rw [← integral_finsetSum _ fun m _ ↦ integrable_indicator_mul_one_add_norm (S m) (hS m) x]
    refine integral_mono_ae (integrable_finsetSum _ fun m _ ↦
      integrable_indicator_mul_one_add_norm (S m) (hS m) x)
      (integrable_indicator_mul_one_add_norm F hF x) ?_
    filter_upwards [hx] with y hy
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  calc ∑ m, ‖moment (S m)‖ ^ 2 ≤ ∑ m, 4 * ∫ x, normWeightedSliceMass u v (S m) x ^ 2 ∂γ :=
        Finset.sum_le_sum fun m _ ↦ norm_moment_sq_le_slices hu hv huv (hS m)
    _ = 4 * ∫ x, ∑ m, normWeightedSliceMass u v (S m) x ^ 2 ∂γ := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun m _ ↦
          integrable_normWeightedSliceMass_sq (u := u) (v := v) (hS m)]
    _ ≤ 4 * ∫ x, normWeightedSliceMass u v F x ^ 2 ∂γ := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_finsetSum _ fun m _ ↦
          integrable_normWeightedSliceMass_sq (u := u) (v := v) (hS m))
          (integrable_normWeightedSliceMass_sq (u := u) (v := v) hF) ?_) (by norm_num)
        filter_upwards [hsum] with x hx
        calc ∑ m, normWeightedSliceMass u v (S m) x ^ 2 ≤
            (∑ m, normWeightedSliceMass u v (S m) x) ^ 2 :=
              sum_sq_le_sq_sum (f := fun m ↦ normWeightedSliceMass u v (S m) x)
                fun m ↦ normWeightedSliceMass_nonneg _ _
          _ ≤ normWeightedSliceMass u v F x ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun m _ ↦ normWeightedSliceMass_nonneg _ _) hx 2

omit hu hv huv in
theorem integrable_weightedSliceMass_sq {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : MeasurableSet M) {β : ℝ} (hβ : β < 1 / 2) :
    Integrable (fun x ↦ weightedSliceMass u v M β x ^ 2) γ := by
  have hB := weightedSliceMass_le (u := u) (v := v) M hβ
  refine (integrable_const ((((√(1 - 2 * β)) ^ 2)⁻¹) ^ 2)).mono'
    ((measurable_weightedSliceMass (u := u) (v := v) hM β).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (weightedSliceMass_nonneg (u := u) (v := v) M β x) (hB x) 2

theorem normWeightedSliceMass_le_of_subset {M F : Set (EuclideanSpace ℝ (Fin n))}
    (hM : MeasurableSet M) (hF : MeasurableSet F) {R : ℝ}
    (hFM : F ⊆ M ∩ {x | R ^ 2 < planeNormSq u v x}) (x : EuclideanSpace ℝ (Fin n)) :
    normWeightedSliceMass u v F x ≤
      5 * exp (-(4 / 255 * R ^ 2)) * weightedSliceMass u v M (8 / 255) x := by
  rw [normWeightedSliceMass, weightedSliceMass, ← integral_const_mul]
  have hc : 0 ≤ 5 * exp (-(4 / 255 * R ^ 2)) := by positivity
  have hGm : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦
      M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x, y)) :=
    (measurable_one.indicator hM).comp ((measurable_orthogonalSum u v).comp
      (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ 5 * exp (-(4 / 255 * R ^ 2)) *
      (M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x, y)) *
        exp (8 / 255 * ‖y‖ ^ 2))) γ₂ := by
    refine ((integrable_exp_mul_sq_norm (n := 2) (β := 8 / 255) (by norm_num)).const_mul
      (5 * exp (-(4 / 255 * R ^ 2)))).mono'
      ((hGm.mul (Continuous.measurable (by fun_prop))).const_mul _).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have h0 : 0 ≤ M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x, y)) := by
      by_cases hy : orthogonalSum u v (x, y) ∈ M <;> simp [hy]
    have h1 : M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x, y)) ≤ 1 := by
      by_cases hy : orthogonalSum u v (x, y) ∈ M <;> simp [hy]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (mul_nonneg h0 (exp_pos _).le))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (exp_pos _).le h1) hc
  refine integral_mono (integrable_indicator_mul_one_add_norm F hF x) hi fun y ↦ ?_
  dsimp only
  by_cases hy : orthogonalSum u v (x, y) ∈ F
  · have h := hFM hy
    rw [indicator_of_mem hy, indicator_of_mem h.1, Pi.one_apply, one_mul, one_mul]
    have hR : R ^ 2 < ‖y‖ ^ 2 := by
      have h2 : R ^ 2 < planeNormSq u v (orthogonalSum u v (x, y)) := h.2
      rw [planeNormSq_orthogonalSum hu hv huv, planeNormSq_basisFun] at h2
      exact h2
    have := one_add_le_exp_mul (norm_nonneg y) hR
    linarith
  · rw [indicator_of_notMem hy, zero_mul]
    exact mul_nonneg hc (mul_nonneg (by
      by_cases hy' : orthogonalSum u v (x, y) ∈ M <;> simp [hy']) (exp_pos _).le)

theorem integral_normWeightedSliceMass_sq_le {M F : Set (EuclideanSpace ℝ (Fin n))}
    (hM : MeasurableSet M) (hF : MeasurableSet F) {R : ℝ}
    (hFM : F ⊆ M ∩ {x | R ^ 2 < planeNormSq u v x}) :
    ∫ x, normWeightedSliceMass u v F x ^ 2 ∂γ ≤
      25 * exp (-(8 / 255 * R ^ 2)) * ∫ x, weightedSliceMass u v M (8 / 255) x ^ 2 ∂γ := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_normWeightedSliceMass_sq (u := u) (v := v) hF)
    ((integrable_weightedSliceMass_sq (u := u) (v := v) hM (by norm_num)).const_mul _) fun x ↦ ?_
  have h := normWeightedSliceMass_le_of_subset hu hv huv hM hF hFM x
  have h0 := normWeightedSliceMass_nonneg (u := u) (v := v) F x
  have he : exp (-(8 / 255 * R ^ 2)) = exp (-(4 / 255 * R ^ 2)) ^ 2 := by
    rw [← exp_nat_mul]
    ring_nf
  dsimp only
  rw [he]
  calc normWeightedSliceMass u v F x ^ 2 ≤
      (5 * exp (-(4 / 255 * R ^ 2)) * weightedSliceMass u v M (8 / 255) x) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = 25 * exp (-(4 / 255 * R ^ 2)) ^ 2 * weightedSliceMass u v M (8 / 255) x ^ 2 := by ring

end Orthonormal

end B0172
