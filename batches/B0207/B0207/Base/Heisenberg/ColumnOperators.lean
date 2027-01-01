module

public import B0207.Base.CStar.RadonNikodym
public import B0207.Base.Heisenberg.ColumnDerivative
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0207

open MeasureTheory Set ComplexConjugate Metric ContinuousLinearMap
open scoped ContDiff ComplexOrder InnerProductSpace

noncomputable def bumpFunction (n : ℕ) : ContDiffBump (0 : ℝ × ℝ × ℝ) :=
  ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩

theorem bumpFunction_eq_one {n : ℕ} {x : ℝ × ℝ × ℝ} (hx : ‖x‖ ≤ n + 1) :
    bumpFunction n x = 1 := by
  refine (bumpFunction n).one_of_mem_closedBall ?_
  show x ∈ closedBall 0 ((n : ℝ) + 1)
  rwa [mem_closedBall_zero_iff]

theorem exists_bumpFunction_eq_one {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ n : ℕ, ∀ x ∈ K, ‖x‖ ≤ n + 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨⌈R⌉₊, fun x hx => ?_⟩
  have := mem_closedBall_zero_iff.1 (hR hx)
  linarith [Nat.le_ceil R]

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {F : ℝ × ℝ × ℝ → StrongDual ℂ B} {u : Fin 2 → B} {κ : ℝ}

noncomputable def columnDerivative (F : ℝ × ℝ × ℝ → StrongDual ℂ B) (u : Fin 2 → B)
    (ψ : ℝ × ℝ × ℝ → ℝ) : StrongDual ℂ B :=
  columnFunctional (horizontalGradient F ψ) u

omit [PartialOrder B] [StarOrderedRing B] in
theorem columnDerivative_smul_add (hF : Continuous F) {φ ψ : ℝ × ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (c : ℝ) :
    columnDerivative F u (c • φ + ψ) = c • columnDerivative F u φ + columnDerivative F u ψ := by
  unfold columnDerivative
  rw [horizontalGradient_smul_add hF hφ hφc hψ hψc]
  ext x
  simp only [columnFunctional_apply, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply,
    Finset.sum_add_distrib, Finset.smul_sum]

omit [PartialOrder B] [StarOrderedRing B] in
theorem columnDerivative_smul {φ : ℝ × ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ) (c : ℝ) :
    columnDerivative F u (c • φ) = c • columnDerivative F u φ := by
  have h : horizontalGradient F (c • φ) = c • horizontalGradient F φ := by
    funext i
    exact distributionalDerivative_smul_right _ _ c hφ
  unfold columnDerivative
  rw [h]
  ext x
  simp only [columnFunctional_apply, Pi.smul_apply, smul_apply, Finset.smul_sum]

theorem columnDerivative_nonneg (hA : ColumnNormAttained F u κ) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y) {x : B}
    (hx : 0 ≤ x) : 0 ≤ columnDerivative F u φ x := by
  have h := hA.monotone_of_nonneg hφ hφc hφ0 hx
  rwa [map_zero] at h

theorem columnDerivative_mono (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {φ ψ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hle : ∀ y, φ y ≤ ψ y) {x : B}
    (hx : 0 ≤ x) : columnDerivative F u φ x ≤ columnDerivative F u ψ x := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have e : ψ = (1 : ℝ) • φ + (ψ - φ) := by
    funext y
    simp
  have hd := columnDerivative_nonneg hA (hψ.sub hφ) (hψc.sub hφc)
    (fun y => sub_nonneg.2 (hle y)) hx
  rw [e, columnDerivative_smul_add (ψ := ψ - φ) hF h1 hφc (h2.sub h1) (hψc.sub hφc), one_smul,
    add_apply]
  exact le_add_of_nonneg_right hd

noncomputable def referenceCoefficient (F : ℝ × ℝ × ℝ → StrongDual ℂ B) (u : Fin 2 → B)
    (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ (n + 1) * (1 + ‖columnDerivative F u (bumpFunction n)‖))⁻¹

noncomputable def referenceFunctional (F : ℝ × ℝ × ℝ → StrongDual ℂ B) (u : Fin 2 → B) :
    StrongDual ℂ B :=
  ∑' n, referenceCoefficient F u n • columnDerivative F u (bumpFunction n)

omit [PartialOrder B] [StarOrderedRing B] in
theorem referenceCoefficient_pos (n : ℕ) : 0 < referenceCoefficient F u n := by
  unfold referenceCoefficient
  positivity

omit [PartialOrder B] [StarOrderedRing B] in
theorem norm_referenceCoefficient_smul_le (n : ℕ) :
    ‖referenceCoefficient F u n • columnDerivative F u (bumpFunction n)‖ ≤ (1 / 2 : ℝ) ^ n := by
  rw [norm_smul, Real.norm_of_nonneg (referenceCoefficient_pos n).le, referenceCoefficient]
  set a := ‖columnDerivative F u (bumpFunction n)‖
  have ha : 0 ≤ a := norm_nonneg _
  calc ((2 : ℝ) ^ (n + 1) * (1 + a))⁻¹ * a = ((2 : ℝ) ^ (n + 1))⁻¹ * (a / (1 + a)) := by
        rw [mul_inv, mul_assoc, div_eq_inv_mul]
    _ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by linarith))
          (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ n := by
        rw [mul_one, one_div_pow, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))

omit [PartialOrder B] [StarOrderedRing B] in
theorem summable_referenceFunctional :
    Summable fun n => referenceCoefficient F u n • columnDerivative F u (bumpFunction n) :=
  Summable.of_norm_bounded summable_geometric_two norm_referenceCoefficient_smul_le

omit [PartialOrder B] [StarOrderedRing B] in
theorem referenceFunctional_apply (x : B) :
    referenceFunctional F u x =
      ∑' n, referenceCoefficient F u n • columnDerivative F u (bumpFunction n) x := by
  have h := (ContinuousLinearMap.apply ℂ ℂ x).map_tsum
    (summable_referenceFunctional (F := F) (u := u))
  simp only [ContinuousLinearMap.apply_apply, smul_apply] at h
  rw [referenceFunctional]
  exact h

omit [PartialOrder B] [StarOrderedRing B] in
theorem summable_referenceFunctional_apply (x : B) :
    Summable fun n => referenceCoefficient F u n • columnDerivative F u (bumpFunction n) x :=
  summable_referenceFunctional.mapL (ContinuousLinearMap.apply ℂ ℂ x)

theorem referenceCoefficient_smul_nonneg (hA : ColumnNormAttained F u κ) (n : ℕ) {x : B}
    (hx : 0 ≤ x) : 0 ≤ referenceCoefficient F u n • columnDerivative F u (bumpFunction n) x := by
  rw [Complex.real_smul]
  exact mul_nonneg (Complex.zero_le_real.2 (referenceCoefficient_pos n).le)
    (columnDerivative_nonneg hA (bumpFunction n).contDiff (bumpFunction n).hasCompactSupport
      (fun y => (bumpFunction n).nonneg) hx)

theorem referenceFunctional_nonneg (hA : ColumnNormAttained F u κ) {x : B} (hx : 0 ≤ x) :
    0 ≤ referenceFunctional F u x := by
  rw [referenceFunctional_apply]
  exact tsum_nonneg fun n => referenceCoefficient_smul_nonneg hA n hx

theorem le_referenceFunctional (hA : ColumnNormAttained F u κ) (n : ℕ) {x : B} (hx : 0 ≤ x) :
    referenceCoefficient F u n • columnDerivative F u (bumpFunction n) x ≤
      referenceFunctional F u x := by
  rw [referenceFunctional_apply]
  exact (summable_referenceFunctional_apply x).le_tsum n fun j _ =>
    referenceCoefficient_smul_nonneg hA j hx

noncomputable def referenceState (hA : ColumnNormAttained F u κ) : B →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (referenceFunctional F u).toLinearMap fun _ hx =>
    referenceFunctional_nonneg hA hx

theorem referenceState_apply (hA : ColumnNormAttained F u κ) (x : B) :
    referenceState hA x = referenceFunctional F u x :=
  rfl

theorem columnDerivative_le_referenceState (hA : ColumnNormAttained F u κ) (n : ℕ) {x : B}
    (hx : 0 ≤ x) : columnDerivative F u (bumpFunction n) x ≤
      ((referenceCoefficient F u n)⁻¹ : ℝ) * referenceState hA x := by
  have h := le_referenceFunctional hA n hx
  rw [Complex.real_smul] at h
  have hc := referenceCoefficient_pos (F := F) (u := u) n
  have h' := mul_le_mul_of_nonneg_left h (Complex.zero_le_real.2 (inv_pos.2 hc).le)
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
    at h'
  exact h'

theorem norm_columnDerivative_star_mul_le (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {n : ℕ} {M : ℝ}
    (hM : ∀ y, |ψ y| ≤ M) (hsupp : ∀ y, (n : ℝ) + 1 < ‖y‖ → ψ y = 0) (a b : B) :
    ‖columnDerivative F u ψ (star a * b)‖ ≤
      3 * M * (referenceCoefficient F u n)⁻¹ * ‖(referenceState hA).toPreGNS a‖ *
        ‖(referenceState hA).toPreGNS b‖ := by
  set ρ := referenceState hA
  set χ : ℝ × ℝ × ℝ → ℝ := ⇑(bumpFunction n)
  set c := referenceCoefficient F u n with hc
  have hc0 : 0 < c := referenceCoefficient_pos n
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hχ : ContDiff ℝ ∞ χ := (bumpFunction n).contDiff
  have hχc : HasCompactSupport χ := (bumpFunction n).hasCompactSupport
  have hχ0 : ∀ y, 0 ≤ χ y := fun y => (bumpFunction n).nonneg
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hpos : ∀ y, 0 ≤ (M • χ + ψ) y := by
    intro y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hy : ‖y‖ ≤ (n : ℝ) + 1
    · rw [show χ y = 1 from bumpFunction_eq_one hy, mul_one]
      linarith [neg_abs_le (ψ y), hM y]
    · rw [hsupp y (lt_of_not_ge hy), add_zero]
      exact mul_nonneg hM0 (hχ0 y)
  have hle2 : ∀ y, (M • χ + ψ) y ≤ ((2 * M) • χ) y := by
    intro y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hy : ‖y‖ ≤ (n : ℝ) + 1
    · rw [show χ y = 1 from bumpFunction_eq_one hy]
      linarith [le_abs_self (ψ y), hM y]
    · rw [hsupp y (lt_of_not_ge hy), add_zero]
      nlinarith [mul_nonneg hM0 (hχ0 y)]
  have hs1 : ContDiff ℝ ∞ (M • χ + ψ) := (hχ.const_smul M).add hψ
  have hs1c : HasCompactSupport (M • χ + ψ) :=
    (hχc.mono (Function.support_const_smul_subset M χ)).add hψc
  have hs2 : ContDiff ℝ ∞ ((2 * M) • χ) := hχ.const_smul (2 * M)
  have hs2c : HasCompactSupport ((2 * M) • χ) := hχc.mono (Function.support_const_smul_subset _ χ)
  have hdec : columnDerivative F u ψ =
      columnDerivative F u (M • χ + ψ) - M • columnDerivative F u χ := by
    rw [columnDerivative_smul_add hF hχ1 hχc hψ1 hψc]
    abel
  have hχρ : ∀ x : B, 0 ≤ x → columnDerivative F u χ x ≤ ((c⁻¹ : ℝ) : ℂ) * ρ x :=
    fun x hx => columnDerivative_le_referenceState hA n hx
  have k1 : ∀ a b : B, ‖columnDerivative F u (M • χ + ψ) (star a * b)‖ ≤
      (2 * M * c⁻¹) * ‖ρ.toPreGNS a‖ * ‖ρ.toPreGNS b‖ := by
    refine norm_map_star_mul_le_of_le ρ (columnDerivative F u (M • χ + ψ)).toLinearMap
      (fun a => columnDerivative_nonneg hA hs1 hs1c hpos (star_mul_self_nonneg a))
      (mul_nonneg (by linarith) (inv_nonneg.2 hc0.le)) (fun a => ?_)
    have h1 := columnDerivative_mono hA hF hs1 hs1c hs2 hs2c hle2 (star_mul_self_nonneg a)
    rw [columnDerivative_smul (hχ1.differentiable one_ne_zero), smul_apply, Complex.real_smul]
      at h1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (hχρ _ (star_mul_self_nonneg a))
      (Complex.zero_le_real.2 (by linarith : (0 : ℝ) ≤ 2 * M))
    calc ((2 * M : ℝ) : ℂ) * columnDerivative F u χ (star a * a) ≤
          ((2 * M : ℝ) : ℂ) * (((c⁻¹ : ℝ) : ℂ) * ρ (star a * a)) := h2
      _ = ((2 * M * c⁻¹ : ℝ) : ℂ) * ρ (star a * a) := by push_cast; ring
  have k2 : ∀ a b : B, ‖(M • columnDerivative F u χ) (star a * b)‖ ≤
      (M * c⁻¹) * ‖ρ.toPreGNS a‖ * ‖ρ.toPreGNS b‖ := by
    refine norm_map_star_mul_le_of_le ρ (M • columnDerivative F u χ).toLinearMap (fun a => ?_)
      (mul_nonneg hM0 (inv_nonneg.2 hc0.le)) (fun a => ?_)
    · show 0 ≤ (M • columnDerivative F u χ) (star a * a)
      rw [smul_apply, Complex.real_smul]
      exact mul_nonneg (Complex.zero_le_real.2 hM0)
        (columnDerivative_nonneg hA hχ hχc hχ0 (star_mul_self_nonneg a))
    · show (M • columnDerivative F u χ) (star a * a) ≤ _
      rw [smul_apply, Complex.real_smul]
      have h2 := mul_le_mul_of_nonneg_left (hχρ _ (star_mul_self_nonneg a))
        (Complex.zero_le_real.2 hM0)
      calc (M : ℂ) * columnDerivative F u χ (star a * a) ≤
            (M : ℂ) * (((c⁻¹ : ℝ) : ℂ) * ρ (star a * a)) := h2
        _ = ((M * c⁻¹ : ℝ) : ℂ) * ρ (star a * a) := by push_cast; ring
  rw [hdec, sub_apply]
  calc ‖columnDerivative F u (M • χ + ψ) (star a * b) -
        (M • columnDerivative F u χ) (star a * b)‖ ≤
        ‖columnDerivative F u (M • χ + ψ) (star a * b)‖ +
          ‖(M • columnDerivative F u χ) (star a * b)‖ := norm_sub_le _ _
    _ ≤ 2 * M * c⁻¹ * ‖ρ.toPreGNS a‖ * ‖ρ.toPreGNS b‖ +
          M * c⁻¹ * ‖ρ.toPreGNS a‖ * ‖ρ.toPreGNS b‖ := add_le_add (k1 a b) (k2 a b)
    _ = 3 * M * c⁻¹ * ‖ρ.toPreGNS a‖ * ‖ρ.toPreGNS b‖ := by ring

theorem exists_bound_columnDerivative (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ C, 0 ≤ C ∧ ∀ a b : B, ‖columnDerivative F u ψ (star a * b)‖ ≤
      C * ‖(referenceState hA).toPreGNS a‖ * ‖(referenceState hA).toPreGNS b‖ := by
  obtain ⟨n, hn⟩ := exists_bumpFunction_eq_one hψc.isCompact
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨3 * M * (referenceCoefficient F u n)⁻¹,
    mul_nonneg (mul_nonneg (by norm_num) hM0) (inv_nonneg.2 (referenceCoefficient_pos n).le),
    norm_columnDerivative_star_mul_le hA hF hψ hψc (fun y => by simpa using hM y)
      (fun y hy => ?_)⟩
  by_contra h0
  exact absurd (hn y (subset_tsupport ψ h0)) (not_le.2 hy)

open Classical in
noncomputable def columnOperator (hA : ColumnNormAttained F u κ) (ψ : ℝ × ℝ × ℝ → ℝ) :
    (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS :=
  if h : ∃ C, 0 ≤ C ∧ ∀ a b : B, ‖columnDerivative F u ψ (star a * b)‖ ≤
      C * ‖(referenceState hA).toPreGNS a‖ * ‖(referenceState hA).toPreGNS b‖ then
    radonNikodym (referenceState hA) (columnDerivative F u ψ).toLinearMap h.choose_spec.2
      h.choose_spec.1
  else 0

theorem inner_columnOperator (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (a b : B) :
    ⟪columnOperator hA ψ (toGNS (referenceState hA) a), toGNS (referenceState hA) b⟫_ℂ =
      columnDerivative F u ψ (star a * b) := by
  rw [columnOperator,
    dite_eq_left_of_eq_true (eq_true (exists_bound_columnDerivative hA hF hψ hψc))]
  exact inner_radonNikodym_toGNS _ _ _ _ a b

theorem columnOperator_eq (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ a b : B, ‖columnDerivative F u ψ (star a * b)‖ ≤
      C * ‖(referenceState hA).toPreGNS a‖ * ‖(referenceState hA).toPreGNS b‖) :
    columnOperator hA ψ = radonNikodym (referenceState hA) (columnDerivative F u ψ).toLinearMap
      hC hC0 :=
  eq_of_inner_toGNS_left _ fun a b => by
    rw [inner_columnOperator hA hF hψ hψc, inner_radonNikodym_toGNS]
    rfl

theorem norm_columnOperator_le (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ a b : B, ‖columnDerivative F u ψ (star a * b)‖ ≤
      C * ‖(referenceState hA).toPreGNS a‖ * ‖(referenceState hA).toPreGNS b‖) :
    ‖columnOperator hA ψ‖ ≤ C := by
  rw [columnOperator_eq hA hF hψ hψc hC0 hC]
  exact norm_radonNikodym_le _ _ _ _

theorem exists_local_bound_columnOperator (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C, ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ M,
      (∀ x, x ∉ K → ψ x = 0) → (∀ x, |ψ x| ≤ M) → ‖columnOperator hA ψ‖ ≤ C * M := by
  obtain ⟨n, hn⟩ := exists_bumpFunction_eq_one hK
  refine ⟨3 * (referenceCoefficient F u n)⁻¹, fun ψ hψ hψc M hK0 hM => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hb := norm_columnDerivative_star_mul_le hA hF hψ hψc hM (fun y hy => hK0 y fun hyK =>
    absurd (hn y hyK) (not_le.2 hy))
  refine (norm_columnOperator_le hA hF hψ hψc
    (mul_nonneg (mul_nonneg (by norm_num) hM0) (inv_nonneg.2 (referenceCoefficient_pos n).le))
    hb).trans (le_of_eq ?_)
  ring

theorem isSelfAdjoint_columnOperator (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    IsSelfAdjoint (columnOperator hA ψ) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_columnDerivative hA hF hψ hψc
  rw [columnOperator_eq hA hF hψ hψc hC0 hC]
  exact isSelfAdjoint_radonNikodym _ _ _ _ (hA.map_star hF hψ hψc)

theorem columnOperator_nonneg (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) : 0 ≤ columnOperator hA ψ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_columnDerivative hA hF hψ hψc
  rw [columnOperator_eq hA hF hψ hψc hC0 hC]
  exact nonneg_radonNikodym _ _ _ _ (hA.map_star hF hψ hψc)
    (fun a => columnDerivative_nonneg hA hψ hψc hψ0 (star_mul_self_nonneg a))

theorem commute_columnOperator (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (c : B) :
    Commute (columnOperator hA ψ) ((referenceState hA).gnsStarAlgHom c) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_columnDerivative hA hF hψ hψc
  rw [columnOperator_eq hA hF hψ hψc hC0 hC]
  exact commute_radonNikodym _ _ _ _ c

theorem columnOperator_smul_add (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {φ ψ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (c : ℝ) :
    columnOperator hA (c • φ + ψ) = (c : ℂ) • columnOperator hA φ + columnOperator hA ψ := by
  have hs : ContDiff ℝ ∞ (c • φ + ψ) := (hφ.const_smul c).add hψ
  have hsc : HasCompactSupport (c • φ + ψ) :=
    (hφc.mono (Function.support_const_smul_subset c φ)).add hψc
  refine eq_of_inner_toGNS_left _ fun a b => ?_
  rw [inner_columnOperator hA hF hs hsc, add_apply, smul_apply, inner_add_left, inner_smul_left,
    inner_columnOperator hA hF hφ hφc, inner_columnOperator hA hF hψ hψc,
    columnDerivative_smul_add hF (hφ.of_le (by exact_mod_cast le_top)) hφc
      (hψ.of_le (by exact_mod_cast le_top)) hψc, add_apply, smul_apply, Complex.real_smul,
    Complex.conj_ofReal]

theorem vectorFunctional_columnOperator (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    vectorFunctional (referenceState hA) (columnOperator hA ψ) = columnDerivative F u ψ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_columnDerivative hA hF hψ hψc
  rw [columnOperator_eq hA hF hψ hψc hC0 hC]
  ext a
  exact vectorFunctional_radonNikodym _ _ _ _ (hA.map_star hF hψ hψc) a

theorem norm_le_one_of_columnNormAttained (hA : ColumnNormAttained F u κ) (i : Fin 2) :
    ‖u i‖ ≤ 1 := by
  have h1 : star (u i) * u i ≤ ∑ j, star (u j) * u j :=
    Finset.single_le_sum (f := fun j => star (u j) * u j)
      (fun j _ => star_mul_self_nonneg (u j)) (Finset.mem_univ i)
  have h2 : ‖star (u i) * u i‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).2
      (h1.trans hA.sum_star_mul_le_one)
  rw [CStarRing.norm_star_mul_self] at h2
  nlinarith [norm_nonneg (u i)]

theorem referenceState_mul_eq (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b)) (i : Fin 2) (b : B) :
    referenceState hA (b * u i) = referenceState hA (star (u i) * b) := by
  rw [referenceState_apply, referenceState_apply, referenceFunctional_apply,
    referenceFunctional_apply]
  refine tsum_congr fun n => ?_
  have h := hA.apply_mul_eq_apply_star_mul hF hsa (bumpFunction n).contDiff
    (bumpFunction n).hasCompactSupport i b
  change referenceCoefficient F u n • columnDerivative F u (bumpFunction n) (b * u i) = _
  unfold columnDerivative
  rw [h]

noncomputable def columnRightMul (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b)) (i : Fin 2) :
    (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS :=
  gnsRightMul (referenceState hA) (norm_le_one_of_columnNormAttained hA i)
    (referenceState_mul_eq hA hF hsa i)

theorem commute_columnOperator_columnRightMul (hA : ColumnNormAttained F u κ)
    (hF : Continuous F) (hsa : ∀ x b, F x (star b) = conj (F x b)) {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (i : Fin 2) :
    Commute (columnOperator hA ψ) (columnRightMul hA hF hsa i) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_columnDerivative hA hF hψ hψc
  rw [columnOperator_eq hA hF hψ hψc hC0 hC]
  exact commute_radonNikodym_gnsRightMul _ _ _ _ _ _
    (hA.apply_mul_eq_apply_star_mul hF hsa hψ hψc i)

theorem vectorFunctional_columnRightMul_mul (hA : ColumnNormAttained F u κ)
    (hF : Continuous F) (hsa : ∀ x b, F x (star b) = conj (F x b)) {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (i : Fin 2) :
    vectorFunctional (referenceState hA) (columnRightMul hA hF hsa i * columnOperator hA ψ) =
      horizontalGradient F ψ i := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_columnDerivative hA hF hψ hψc
  rw [columnOperator_eq hA hF hψ hψc hC0 hC]
  ext a
  have hh : ∀ a, (columnDerivative F u ψ).toLinearMap (star a) =
      conj ((columnDerivative F u ψ).toLinearMap a) := hA.map_star hF hψ hψc
  rw [columnRightMul, vectorFunctional_gnsRightMul_mul_radonNikodym _ _ _ _ _ _ hh,
    hA.apply_eq_star_mul hF hsa hψ hψc]
  rfl

end B0207
