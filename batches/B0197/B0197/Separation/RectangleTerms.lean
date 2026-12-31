module

public import B0197.Separation.GoodPoint
public import B0197.Separation.Diagonal

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set Metric
open scoped ZeroAtInfty

noncomputable section

variable {k l : ℕ}

def horizVector (ξ : Fin l ⊕ Fin l → ℝ) : (Fin l → ℝ) × (Fin l → ℝ) :=
  ∑ i, ξ i • horizBasisVec i

theorem horizCoord_horizVector (ξ : Fin l ⊕ Fin l → ℝ) (j : Fin l ⊕ Fin l) :
    horizCoord (horizVector ξ) j = ξ j := by
  cases j with
  | inl j =>
    simp [horizVector, horizCoord, horizBasisVec, Fintype.sum_sum_type, Prod.fst_sum,
      Finset.sum_apply, Pi.single_apply]
  | inr j =>
    simp [horizVector, horizCoord, horizBasisVec, Fintype.sum_sum_type, Prod.snd_sum,
      Finset.sum_apply, Pi.single_apply]

theorem norm_le_horizNorm_horizVector (ξ : Fin l ⊕ Fin l → ℝ) : ‖ξ‖ ≤ horizNorm (horizVector ξ) :=
  (pi_norm_le_iff_of_nonneg (horizNorm_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs, ← horizCoord_horizVector ξ i]
    exact abs_horizCoord_le _ i

theorem norm_horizCoord_le (p : (Fin l → ℝ) × (Fin l → ℝ)) : ‖horizCoord p‖ ≤ horizNorm p :=
  (pi_norm_le_iff_of_nonneg (horizNorm_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact abs_horizCoord_le p i

def tableVector (q : ℕ) : C(TableSpace k, HorizontalSpace k) :=
  ⟨fun y => ∑ s, (y (q, s) : ℝ) • horizontalBasis k s,
    continuous_finsetSum _ fun s _ => by fun_prop⟩

theorem tableVector_apply (q : ℕ) (y : TableSpace k) :
    tableVector q y = ∑ s, (y (q, s) : ℝ) • horizontalBasis k s := rfl

theorem tableVector_zero (q : ℕ) : tableVector q (tableZero k) = 0 := by
  simp [tableVector_apply, tableZero]

theorem norm_tableVector_le (q : ℕ) (y : TableSpace k) :
    ‖tableVector q y‖ ≤ Module.finrank ℝ (HorizontalSpace k) := by
  rw [tableVector_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ s, ‖(y (q, s) : ℝ) • horizontalBasis k s‖ ≤ ∑ _s : Fin (Module.finrank ℝ
        (HorizontalSpace k)), (1 : ℝ) := Finset.sum_le_sum fun s _ => by
          rw [norm_smul, (horizontalBasis k).orthonormal.1 s, mul_one, Real.norm_eq_abs]
          exact abs_le.2 ⟨(y (q, s)).2.1, (y (q, s)).2.2⟩
    _ = Module.finrank ℝ (HorizontalSpace k) := by simp

def scaledTableVector (χ : C(TableSpace k, ℝ)) (q : ℕ) : C(TableSpace k, HorizontalSpace k) :=
  ⟨fun y => χ y • tableVector q y, χ.continuous.smul (tableVector q).continuous⟩

theorem scaledTableVector_apply (χ : C(TableSpace k, ℝ)) (q : ℕ) (y : TableSpace k) :
    scaledTableVector χ q y = χ y • tableVector q y := rfl

theorem norm_scaledTableVector_le (χ : C(TableSpace k, ℝ)) (q : ℕ) (y : TableSpace k) :
    ‖scaledTableVector χ q y‖ ≤ Module.finrank ℝ (HorizontalSpace k) * |χ y| := by
  rw [scaledTableVector_apply, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_tableVector_le q y) (abs_nonneg _)

theorem transferField_tableVector (hk : 0 < k) (a : ℕ → Test k) (ha : ∀ q, a q ∈ testBall k)
    (q : ℕ) : transferField (continuous_tableMap hk a ha) (tendsto_tableMap hk a ha)
      (tableVector q).continuous = gradientField hk (a q) := by
  ext x : 1
  rw [transferField_apply, tableVector_zero, sub_zero, tableVector_apply]
  conv_rhs => rw [← (horizontalBasis k).sum_repr' (gradientField hk (a q) x)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [real_inner_comm]
  rfl

theorem transferField_scaledTableVector (hk : 0 < k) (a : ℕ → Test k)
    (ha : ∀ q, a q ∈ testBall k) (χ : C(TableSpace k, ℝ)) (q : ℕ) (x : Heis k) :
    transferField (continuous_tableMap hk a ha) (tendsto_tableMap hk a ha)
      (scaledTableVector χ q).continuous x = χ (tableMap hk a ha x) • gradientField hk (a q) x := by
  rw [transferField_apply, scaledTableVector_apply, scaledTableVector_apply, tableVector_zero,
    smul_zero, sub_zero, ← transferField_tableVector hk a ha q, transferField_apply,
    tableVector_zero, sub_zero]

theorem sum_transferField_scaledTableVector (hk : 0 < k) (a : ℕ → Test k)
    (ha : ∀ q, a q ∈ testBall k) {χ : ℕ → C(TableSpace k, ℝ)} {P : ℕ}
    (hχ : ∑ p ∈ Finset.range P, χ p = 1) (q : ℕ) :
    ∑ p ∈ Finset.range P, transferField (continuous_tableMap hk a ha) (tendsto_tableMap hk a ha)
      (scaledTableVector (χ p) q).continuous = gradientField hk (a q) := by
  ext x : 1
  have hsum : ∀ (s : Finset ℕ) (F : ℕ → HorizontalFields k), (∑ p ∈ s, F p) x = ∑ p ∈ s, F p x :=
    fun s F => by induction s using Finset.induction_on <;> simp_all
  rw [hsum]
  simp only [transferField_scaledTableVector]
  rw [← Finset.sum_smul]
  have h := congrArg (fun F : C(TableSpace k, ℝ) => F (tableMap hk a ha x)) hχ
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.one_apply] at h
  rw [h, one_smul]

variable [Fact (0 < l)]

theorem heisDist_one_mul_le (g h : Heis l) : heisDist 1 (g * h) ≤ heisDist 1 g + heisDist 1 h := by
  refine (heisDist_triangle Fact.out 1 g (g * h)).trans (le_of_eq ?_)
  have e := heisDist_mul_left g 1 h
  rw [mul_one] at e
  rw [e]

theorem heisDist_one_dilation_of_pos {t : ℝ} (ht : 0 < t) (g : Heis l) :
    heisDist 1 (dilation t g) = t * heisDist 1 g := by
  rw [← dilation_one t, heisDist_dilation Fact.out ht, dilation_one]

omit [Fact (0 < l)] in
theorem heisDist_one_horiz_le (q : (Fin l → ℝ) × (Fin l → ℝ)) :
    heisDist 1 (horiz q) ≤ horizNorm q := by
  have h := heisDist_mul_horiz_le (1 : Heis l) q
  rwa [one_mul] at h

theorem heisDist_one_affine_le (g₀ : Heis l) {t : ℝ} (ht : 0 < t) (w : Heis l) :
    heisDist 1 (g₀ * dilation t w) ≤ heisDist 1 g₀ + t * heisDist 1 w :=
  (heisDist_one_mul_le g₀ _).trans_eq (by rw [heisDist_one_dilation_of_pos ht])

theorem mem_closedBall_iff_heisDist {g : Heis l} {r : ℝ} :
    g ∈ closedBall (1 : Heis l) r ↔ heisDist 1 g ≤ r := by
  rw [mem_closedBall, dist_eq_heisDist, heisDist_comm]

theorem functional_eq_sum_side {y : Fin l ⊕ Fin l → Heis l → LiftSpace k}
    (hy : ∀ i, StronglyMeasurable (y i)) {M : ℝ} (hyM : ∀ i g, ‖y i g‖ ≤ M)
    {ζ : Heis l → ℝ} (hζc : Continuous ζ) {ρ : ℝ} (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ)
    (g₀ : Heis l) {t : ℝ} (ht : 0 < t) (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ)
    {z : LiftSpace k}
    (hz : ∀ G, z.functional G = ∑ i, ∫ g, rectangleWeight ζ g₀ t p N i g * (y i g).functional G)
    (G : HorizontalFields k) :
    z.functional G = ∑ j ∈ Finset.range N, ∫ g, sideWeight ζ g₀ t (stepPoint p j) (p j) g *
      ∑ i, horizCoord (p j) i * (y i g).functional G := by
  have hF : ∀ i, StronglyMeasurable fun g => (y i g).functional G := fun i =>
    (liftEval G).continuous.comp_stronglyMeasurable (hy i)
  have hFb : ∀ i g, ‖(y i g).functional G‖ ≤ M * ‖G‖ := fun i g =>
    ((y i g).functional.le_opNorm G).trans (mul_le_mul_of_nonneg_right
      ((y i g).norm_functional_le.trans (hyM i g)) (norm_nonneg G))
  have hint : ∀ j i, Integrable fun g => sideWeight ζ g₀ t (stepPoint p j) (p j) g *
      (horizCoord (p j) i * (y i g).functional G) := fun j i =>
    ((integrable_sideWeight hζc hζ g₀ ht _ _).norm.mul_const
      (|horizCoord (p j) i| * (M * ‖G‖))).mono'
      ((continuous_sideWeight hζc g₀ t _ _).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.mul (hF i).aestronglyMeasurable))
      (Eventually.of_forall fun g => by
        rw [norm_mul, norm_mul, Real.norm_eq_abs (horizCoord (p j) i)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hFb i g) (abs_nonneg _))
          (norm_nonneg _))
  rw [hz]
  have e1 : ∀ i, ∫ g, rectangleWeight ζ g₀ t p N i g * (y i g).functional G =
      ∑ j ∈ Finset.range N, ∫ g, sideWeight ζ g₀ t (stepPoint p j) (p j) g *
        (horizCoord (p j) i * (y i g).functional G) := by
    intro i
    rw [← integral_finsetSum _ fun j _ => hint j i]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [rectangleWeight, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_finsetSum _ fun i _ => hint j i]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [Finset.mul_sum]

theorem norm_functional_le_of_rectangle {y : Fin l ⊕ Fin l → Heis l → LiftSpace k} {M : ℝ}
    (hM : 0 ≤ M) (hyM : ∀ i g, ‖y i g‖ ≤ M) {ζ : Heis l → ℝ} (hζc : Continuous ζ)
    (hζs : HasCompactSupport ζ) {ρ : ℝ} (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ)
    (hζ0 : ∀ u, 0 ≤ ζ u) (hζ1 : ∫ u, ζ u = 1) (g₀ : Heis l) {t : ℝ} (ht : 0 < t)
    (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) {z : LiftSpace k}
    (hz : ∀ G, z.functional G = ∑ i, ∫ g, rectangleWeight ζ g₀ t p N i g * (y i g).functional G) :
    ‖z.functional‖ ≤ Fintype.card (Fin l ⊕ Fin l) * (stepLength p N * M) := by
  have hS := stepLength_nonneg p N
  have hFb : ∀ (G : HorizontalFields k) i g, ‖(y i g).functional G‖ ≤ M * ‖G‖ := fun G i g =>
    ((y i g).functional.le_opNorm G).trans (mul_le_mul_of_nonneg_right
      ((y i g).norm_functional_le.trans (hyM i g)) (norm_nonneg G))
  have hrw : ∀ i, Integrable (rectangleWeight ζ g₀ t p N i) := fun i =>
    (continuous_rectangleWeight hζc g₀ t p N i).integrable_of_hasCompactSupport
      (hasCompactSupport_rectangleWeight hζ g₀ ht p N i)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (mul_nonneg hS hM))
    fun G => ?_
  rw [hz, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∫ g, rectangleWeight ζ g₀ t p N i g * (y i g).functional G|
      ≤ ∑ i, (∫ g, |rectangleWeight ζ g₀ t p N i g|) * (M * ‖G‖) :=
        Finset.sum_le_sum fun i _ => by
          rw [← integral_mul_const]
          refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
            (Eventually.of_forall fun g => abs_nonneg _) ((hrw i).abs.mul_const _)
            (Eventually.of_forall fun g => ?_))
          dsimp only
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le (hFb G i g))
            (abs_nonneg _)
    _ ≤ ∑ _i : Fin l ⊕ Fin l, stepLength p N * (M * ‖G‖) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by
          have h := integral_abs_rectangleWeight_le hζc hζs hζ hζ0 g₀ ht p N i
          rwa [hζ1, mul_one] at h) (mul_nonneg hM (norm_nonneg G))
    _ = Fintype.card (Fin l ⊕ Fin l) * (stepLength p N * M) * ‖G‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem stepPoint_le_stepLength (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) {N j : ℕ} (hj : j < N) :
    heisDist 1 (stepPoint p j) ≤ stepLength p N ∧ horizNorm (p j) ≤ stepLength p N :=
  ⟨(heisDist_one_stepPoint_le Fact.out p j).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 hj.le) fun i _ _ => horizNorm_nonneg (p i)),
    Finset.single_le_sum (f := fun i => horizNorm (p i)) (fun i _ => horizNorm_nonneg (p i))
      (Finset.mem_range.2 hj)⟩

theorem path_mem_closedBall {g₀ : Heis l} (hg₀ : heisDist 1 g₀ ≤ 1) {ρ S t : ℝ} (ht : 0 < t)
    (htρ : t * (ρ + 2 * S) ≤ 3) (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) {N : ℕ}
    (hS : stepLength p N ≤ S) {u : Heis l} (hu : heisDist 1 u ≤ ρ) {j : ℕ} (hj : j < N)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    g₀ * dilation t (u * stepPoint p j * horiz (s • p j)) ∈ closedBall (1 : Heis l) 4 := by
  rw [mem_closedBall_iff_heisDist]
  obtain ⟨h1, h2⟩ := stepPoint_le_stepLength p hj
  have h3 : heisDist 1 (horiz (s • p j)) ≤ S := by
    refine (heisDist_one_horiz_le _).trans ?_
    rw [horizNorm_smul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (horizNorm_nonneg _) hs.2).trans (h2.trans hS)
  have h4 : heisDist 1 (u * stepPoint p j * horiz (s • p j)) ≤ ρ + 2 * S := by
    refine (heisDist_one_mul_le _ _).trans ?_
    have h5 := heisDist_one_mul_le u (stepPoint p j)
    linarith
  refine (heisDist_one_affine_le g₀ ht _).trans ?_
  nlinarith

theorem sideWeight_mem_closedBall {g₀ : Heis l} (hg₀ : heisDist 1 g₀ ≤ 1) {ρ S t : ℝ}
    (ht : 0 < t) (htρ : t * (ρ + 2 * S) ≤ 3) (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) {N : ℕ}
    (hS : stepLength p N ≤ S) {ζ : Heis l → ℝ} (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) {j : ℕ}
    (hj : j < N) {g : Heis l} (hg : sideWeight ζ g₀ t (stepPoint p j) (p j) g ≠ 0) :
    g ∈ closedBall (1 : Heis l) 4 := by
  rw [mem_closedBall_iff_heisDist]
  obtain ⟨h1, h2⟩ := stepPoint_le_stepLength p hj
  have h3 : heisDist g₀ g ≤ t * (ρ + heisDist 1 (stepPoint p j) + horizNorm (p j)) := by
    by_contra h
    exact hg (sideWeight_eq_zero hζ g₀ ht _ _ (not_le.1 h))
  have h4 : heisDist g₀ g ≤ 3 :=
    h3.trans ((mul_le_mul_of_nonneg_left (by linarith) ht.le).trans htρ)
  linarith [heisDist_triangle Fact.out 1 g₀ g]

theorem rectangleWeight_mem_closedBall {g₀ : Heis l} (hg₀ : heisDist 1 g₀ ≤ 1) {ρ t : ℝ}
    (ht : 0 < t) (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ)
    (htρ : t * (ρ + 2 * stepLength p N) ≤ 3) {ζ : Heis l → ℝ}
    (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) (i : Fin l ⊕ Fin l) {g : Heis l}
    (hg : g ∉ closedBall (1 : Heis l) 4) : rectangleWeight ζ g₀ t p N i g = 0 := by
  refine rectangleWeight_eq_zero hζ g₀ ht p N i ?_
  rw [mem_closedBall_iff_heisDist, not_le] at hg
  linarith [heisDist_triangle Fact.out 1 g₀ g]

def sideField {ζ : Heis l → ℝ} (hζc : Continuous ζ) {ρ : ℝ}
    (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) (g₀ : Heis l) {t : ℝ} (ht : 0 < t) (c : Heis l)
    (q : (Fin l → ℝ) × (Fin l → ℝ)) : C₀(Heis l, ℝ) where
  toFun := sideWeight ζ g₀ t c q
  continuous_toFun := continuous_sideWeight hζc g₀ t c q
  zero_at_infty' := (HasCompactSupport.intro (isCompact_closedBall g₀
    (t * (ρ + heisDist 1 c + horizNorm q))) fun g hg => by
      rw [mem_closedBall, dist_eq_heisDist, heisDist_comm, not_le] at hg
      exact sideWeight_eq_zero hζ g₀ ht c q hg).is_zero_at_infty

theorem sideField_apply {ζ : Heis l → ℝ} (hζc : Continuous ζ) {ρ : ℝ}
    (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) (g₀ : Heis l) {t : ℝ} (ht : 0 < t) (c : Heis l)
    (q : (Fin l → ℝ) × (Fin l → ℝ)) (g : Heis l) :
    sideField hζc hζ g₀ ht c q g = sideWeight ζ g₀ t c q g := rfl

theorem abs_sideWeight_le_indicator {ζ : Heis l → ℝ} {ρ B : ℝ}
    (hζ : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) (hB : ∀ u, |ζ u| ≤ B) (g₀ : Heis l) {t S : ℝ}
    (ht : 0 < t) (c : Heis l) (q : (Fin l → ℝ) × (Fin l → ℝ)) (hc : heisDist 1 c ≤ S)
    (hq : horizNorm q ≤ S) (hρ : 0 < ρ + 2 * S) (g : Heis l) :
    |sideWeight ζ g₀ t c q g| ≤ B * (ρ + 2 * S) ^ (2 * l + 2) / (t * (ρ + 2 * S)) ^ (2 * l + 2) *
      (closedBall g₀ (t * (ρ + 2 * S))).indicator 1 g := by
  set ρ' := ρ + 2 * S
  by_cases hg : g ∈ closedBall g₀ (t * ρ')
  · rw [indicator_of_mem hg, Pi.one_apply, mul_one]
    have ht0 : t ≠ 0 := ht.ne'
    have hρ0 : ρ' ≠ 0 := hρ.ne'
    have he : B * ρ' ^ (2 * l + 2) / (t * ρ') ^ (2 * l + 2) = (t ^ (2 * l + 2))⁻¹ * B := by
      rw [mul_pow]
      field_simp
    rw [he]
    exact abs_sideWeight_le hB g₀ ht c q g
  · rw [mem_closedBall, dist_eq_heisDist, heisDist_comm, not_le] at hg
    rw [sideWeight_eq_zero hζ g₀ ht c q (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (by linarith) ht.le) hg), abs_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg ((abs_nonneg _).trans (hB 1)) (by positivity))
      (by positivity)) (indicator_nonneg (fun _ _ => zero_le_one) g)

omit [Fact (0 < l)] in
theorem setIntegral_jointIntegrand_tensorField {π : Heis k → TableSpace k} (hπ : Continuous π)
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 (tableZero k)))
    (y : Fin l ⊕ Fin l → Heis l → LiftSpace k) (s : C₀(Heis l, ℝ)) (ξ : Fin l ⊕ Fin l → ℝ)
    (Ψ : C(TableSpace k, HorizontalSpace k)) {B : Set (Heis l)} (hs : ∀ g ∉ B, s g = 0) :
    ∫ g in B, jointIntegrand hπ hπ0 y (tensorField s (jointValue ξ Ψ)) g =
      ∫ g, s g * ∑ i, ξ i * (y i g).functional (transferField hπ hπ0 Ψ.continuous) := by
  simp only [jointIntegrand_tensorField]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => by rw [hs g hg, zero_mul]

theorem eventually_eventually_forall_finset {ι : Type*} (s : Finset ι) {P : ι → ℕ → ℕ → Prop}
    (h : ∀ i ∈ s, ∀ᶠ j in atTop, ∀ᶠ n in atTop, P i j n) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ i ∈ s, P i j n :=
  ((Filter.eventually_all_finset s).2 h).mono fun _ hj => (Filter.eventually_all_finset s).2 hj

theorem lebesgue_smul {N N' : Heis l → ℝ} {c : ℝ} (hN : ∀ g, N' g = |c| * N g) {g₀ : Heis l}
    (h : ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ s : Heis l → ℝ, Continuous s →
      (∀ g, |s g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
        |(∫ g, s g * N g) - N g₀ * ∫ g, s g| ≤ ε) :
    ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ s : Heis l → ℝ, Continuous s →
      (∀ g, |s g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
        |(∫ g, s g * N' g) - N' g₀ * ∫ g, s g| ≤ ε := by
  intro K ε hε
  obtain ⟨δ, hδ, hδ'⟩ := h K (ε / (|c| + 1)) (by positivity)
  refine ⟨δ, hδ, fun r hr hrδ s hs hsb => ?_⟩
  have h1 := hδ' r hr hrδ s hs hsb
  have e : (∫ g, s g * N' g) - N' g₀ * ∫ g, s g = |c| * ((∫ g, s g * N g) - N g₀ * ∫ g, s g) := by
    simp only [hN]
    rw [show (fun g => s g * (|c| * N g)) = fun g => |c| * (s g * N g) from
      funext fun g => by ring, integral_const_mul]
    ring
  rw [e, abs_mul, abs_abs]
  calc |c| * |(∫ g, s g * N g) - N g₀ * ∫ g, s g| ≤ |c| * (ε / (|c| + 1)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg c]

end

end B0197
