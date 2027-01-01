module

public import B0207.Base.CStar.Column
public import B0207.Base.Heisenberg.DistributionalDerivative
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart

@[expose] public section

namespace B0207

open MeasureTheory Set ComplexConjugate
open scoped ContDiff ComplexOrder

def standardBasis : Fin 2 → ℝ × ℝ :=
  ![(1, 0), (0, 1)]

theorem exists_bump_eq_one {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ χ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x, χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let f : ContDiffBump (0 : ℝ × ℝ × ℝ) :=
    ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, fun x => f.nonneg, fun x => f.le_one,
    fun x hx => f.one_of_mem_closedBall ?_⟩
  refine Metric.closedBall_subset_closedBall ?_ (hR hx)
  show R ≤ max R 0 + 1
  linarith [le_max_left R 0]

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem map_star_of_monotone {f : StrongDual ℂ B} (hf : Monotone f) (a : B) :
    f (star a) = conj (f a) := by
  obtain ⟨x, hx, -, rfl⟩ := CStarAlgebra.exists_sum_four_nonneg a
  have hr : ∀ i, conj (f (x i)) = f (x i) := fun i => by
    have h0 : 0 ≤ f (x i) := by simpa using hf (hx i)
    exact Complex.conj_eq_iff_im.2 (Complex.le_def.1 h0).2.symm
  have hs : ∀ i, star (x i) = x i := fun i => (hx i).isSelfAdjoint.star_eq
  simp only [star_sum, star_smul, map_sum, map_smul, smul_eq_mul, map_mul, hs, hr,
    Complex.star_def]

noncomputable def horizontalGradient (F : ℝ × ℝ × ℝ → StrongDual ℂ B) (ψ : ℝ × ℝ × ℝ → ℝ) :
    Fin 2 → StrongDual ℂ B :=
  fun i => distributionalDerivative (standardBasis i) F ψ

structure ColumnNormAttained (F : ℝ × ℝ × ℝ → StrongDual ℂ B) (u : Fin 2 → B) (κ : ℝ) :
    Prop where
  sum_star_mul_le_one : ∑ i, star (u i) * u i ≤ 1
  norm_sum_le : ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
    ∀ b : Fin 2 → B, ‖∑ i, horizontalGradient F ψ i (b i)‖ ≤
      (κ * ∫ x, ψ x) * Real.sqrt ‖∑ i, b i * star (b i)‖
  sum_eq : ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
    ∑ i, horizontalGradient F ψ i (star (u i)) = ((κ * ∫ x, ψ x : ℝ) : ℂ)

omit [PartialOrder B] [StarOrderedRing B] in
theorem columnFunctional_sub_smul (h₁ h₂ : Fin 2 → StrongDual ℂ B) (c : ℝ) (u : Fin 2 → B) :
    columnFunctional (h₁ - c • h₂) u = columnFunctional h₁ u - c • columnFunctional h₂ u := by
  ext x
  simp only [columnFunctional_apply, Pi.sub_apply, Pi.smul_apply,
    sub_apply, FunLike.coe_smul, Finset.sum_sub_distrib,
    Finset.smul_sum]

omit [PartialOrder B] [StarOrderedRing B] in
theorem horizontalGradient_smul_add {F : ℝ × ℝ × ℝ → StrongDual ℂ B} (hF : Continuous F)
    {φ ψ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (c : ℝ) :
    horizontalGradient F (c • φ + ψ) = c • horizontalGradient F φ + horizontalGradient F ψ := by
  funext i
  simp only [horizontalGradient, Pi.add_apply, Pi.smul_apply]
  rw [distributionalDerivative_add_right (φ := c • φ) _ hF (hφ.const_smul c)
    (hφc.mono (Function.support_const_smul_subset c φ)) hψ hψc,
    distributionalDerivative_smul_right _ _ c (hφ.differentiable one_ne_zero)]

namespace ColumnNormAttained

variable {F : ℝ × ℝ × ℝ → StrongDual ℂ B} {u : Fin 2 → B} {κ : ℝ}

theorem monotone_of_nonneg (hA : ColumnNormAttained F u κ) {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x) :
    Monotone (columnFunctional (horizontalGradient F ψ) u) :=
  (column_attained _ u _ (hA.norm_sum_le ψ hψ hψc hψ0) hA.sum_star_mul_le_one
    (hA.sum_eq ψ hψ hψc hψ0)).1

theorem apply_eq_of_nonneg (hA : ColumnNormAttained F u κ) {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (i : Fin 2)
    (a : B) :
    horizontalGradient F ψ i a = columnFunctional (horizontalGradient F ψ) u (a * u i) :=
  (column_attained _ u _ (hA.norm_sum_le ψ hψ hψc hψ0) hA.sum_star_mul_le_one
    (hA.sum_eq ψ hψ hψc hψ0)).2 i a

theorem exists_nonneg_decomposition {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∃ χ : ℝ × ℝ × ℝ → ℝ, ∃ M : ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧
      0 ≤ M ∧ ∀ x, 0 ≤ M * χ x + ψ x := by
  obtain ⟨χ, hχ, hχc, hχ0, -, hχ1⟩ := exists_bump_eq_one hψc.isCompact
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨χ, M, hχ, hχc, hχ0, hM0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · rw [hχ1 x hx, mul_one]
    have := hM x
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (ψ x)]
  · rw [image_eq_zero_of_notMem_tsupport hx, add_zero]
    exact mul_nonneg hM0 (hχ0 x)

theorem apply_eq (hA : ColumnNormAttained F u κ) (hF : Continuous F) {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (i : Fin 2) (a : B) :
    horizontalGradient F ψ i a = columnFunctional (horizontalGradient F ψ) u (a * u i) := by
  obtain ⟨χ, M, hχ, hχc, hχ0, -, hpos⟩ := exists_nonneg_decomposition hψ hψc
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have e := horizontalGradient_smul_add hF h2 hχc h1 hψc M
  have he : horizontalGradient F ψ =
      horizontalGradient F (M • χ + ψ) - M • horizontalGradient F χ := by
    rw [e]
    abel
  have hs : ContDiff ℝ ∞ (M • χ + ψ) := (hχ.const_smul M).add hψ
  have hsc : HasCompactSupport (M • χ + ψ) :=
    (hχc.mono (Function.support_const_smul_subset M χ)).add hψc
  have k1 := hA.apply_eq_of_nonneg hs hsc hpos i a
  have k2 := hA.apply_eq_of_nonneg hχ hχc hχ0 i a
  rw [he, columnFunctional_sub_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, sub_apply, smul_apply, k1, k2]

theorem map_star (hA : ColumnNormAttained F u κ) (hF : Continuous F) {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (a : B) :
    columnFunctional (horizontalGradient F ψ) u (star a) =
      conj (columnFunctional (horizontalGradient F ψ) u a) := by
  obtain ⟨χ, M, hχ, hχc, hχ0, -, hpos⟩ := exists_nonneg_decomposition hψ hψc
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have e := horizontalGradient_smul_add hF h2 hχc h1 hψc M
  have he : horizontalGradient F ψ =
      horizontalGradient F (M • χ + ψ) - M • horizontalGradient F χ := by
    rw [e]
    abel
  have hs : ContDiff ℝ ∞ (M • χ + ψ) := (hχ.const_smul M).add hψ
  have hsc : HasCompactSupport (M • χ + ψ) :=
    (hχc.mono (Function.support_const_smul_subset M χ)).add hψc
  have k1 := map_star_of_monotone (hA.monotone_of_nonneg hs hsc hpos) a
  have k2 := map_star_of_monotone (hA.monotone_of_nonneg hχ hχc hχ0) a
  rw [he, columnFunctional_sub_smul]
  simp only [sub_apply, smul_apply, k1, k2, map_sub, Complex.real_smul,
    map_mul, Complex.conj_ofReal]

end ColumnNormAttained

omit [PartialOrder B] [StarOrderedRing B] in
theorem distributionalDerivative_apply_star {F : ℝ × ℝ × ℝ → StrongDual ℂ B}
    (hF : Continuous F) (hsa : ∀ x b, F x (star b) = conj (F x b)) {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (v : ℝ × ℝ) (b : B) :
    distributionalDerivative v F ψ (star b) = conj (distributionalDerivative v F ψ b) := by
  have e1 := map_distributionalDerivative
    ((ContinuousLinearMap.apply ℂ ℂ (star b)).restrictScalars ℝ) hF hψ hψc v
  have e2 := map_distributionalDerivative
    ((ContinuousLinearMap.apply ℂ ℂ b).restrictScalars ℝ) hF hψ hψc v
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply] at e1 e2
  rw [e1, e2]
  simp only [distributionalDerivative, hsa]
  rw [map_neg, ← integral_conj]
  congr 2
  funext x
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

namespace ColumnNormAttained

variable {F : ℝ × ℝ × ℝ → StrongDual ℂ B} {u : Fin 2 → B} {κ : ℝ}

theorem apply_mul_eq_apply_star_mul (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b)) {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (i : Fin 2) (a : B) :
    columnFunctional (horizontalGradient F ψ) u (a * u i) =
      columnFunctional (horizontalGradient F ψ) u (star (u i) * a) := by
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  rw [← hA.apply_eq hF hψ hψc i a]
  have k := distributionalDerivative_apply_star hF hsa h1 hψc (standardBasis i) (star a)
  rw [star_star] at k
  change horizontalGradient F ψ i a = conj (horizontalGradient F ψ i (star a)) at k
  rw [k, hA.apply_eq hF hψ hψc i (star a), ← hA.map_star hF hψ hψc, star_mul, star_star]

theorem apply_eq_star_mul (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b)) {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (i : Fin 2) (a : B) :
    horizontalGradient F ψ i a = columnFunctional (horizontalGradient F ψ) u (star (u i) * a) := by
  rw [hA.apply_eq hF hψ hψc, hA.apply_mul_eq_apply_star_mul hF hsa hψ hψc]

omit [StarOrderedRing B] in
theorem apply_one_of_nonneg (hA : ColumnNormAttained F u κ) {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x) :
    columnFunctional (horizontalGradient F ψ) u 1 = ((κ * ∫ x, ψ x : ℝ) : ℂ) := by
  rw [columnFunctional_apply, ← hA.sum_eq ψ hψ hψc hψ0]
  simp only [one_mul]

end ColumnNormAttained

end B0207
