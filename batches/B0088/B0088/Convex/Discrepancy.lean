module

public import B0088.Convex.Duality
public import B0088.Convex.Box
public import B0088.Width.Main
public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

namespace B0088

open MeasureTheory Finset
open scoped ENNReal Pointwise

variable {m : ℕ}

def discrepancyBody (C : Set (Fin m → ℝ)) (b : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {x | (∀ i, |x i| ≤ 1) ∧ ∀ z ∈ C, |∑ i, x i * z i| ≤ ∑ i, b i * z i}

theorem isClosed_discrepancyBody (C : Set (Fin m → ℝ)) (b : Fin m → ℝ) :
    IsClosed (discrepancyBody C b) := by
  have e : discrepancyBody C b = (⋂ i, {x : Fin m → ℝ | |x i| ≤ 1}) ∩
      ⋂ z ∈ C, {x | |∑ i, x i * z i| ≤ ∑ i, b i * z i} := by
    ext x
    simp [discrepancyBody]
  rw [e]
  exact (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_biInter fun z _ => isClosed_le (by fun_prop) continuous_const)

theorem isCompact_discrepancyBody (C : Set (Fin m → ℝ)) (b : Fin m → ℝ) :
    IsCompact (discrepancyBody C b) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_discrepancyBody C b) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Real.norm_eq_abs]; exact hx.1 i

theorem discrepancyBody_combination (C : Set (Fin m → ℝ)) (b b' : Fin m → ℝ) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) {x y : Fin m → ℝ}
    (hx : x ∈ discrepancyBody C b) (hy : y ∈ discrepancyBody C b') :
    a • x + c • y ∈ discrepancyBody C (a • b + c • b') := by
  refine ⟨fun i => ?_, fun z hz => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x i + c * y i| ≤ a * |x i| + c * |y i| := by
          have := abs_add_le (a * x i) (c * y i)
          rwa [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc] at this
      _ ≤ a * 1 + c * 1 := by
          gcongr
          · exact hx.1 i
          · exact hy.1 i
      _ = 1 := by rw [mul_one, mul_one, hac]
  · have e1 : ∑ i, (a • x + c • y) i * z i = a * ∑ i, x i * z i + c * ∑ i, y i * z i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : ∑ i, (a • b + c • b') i * z i = a * ∑ i, b i * z i + c * ∑ i, b' i * z i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, e2]
    calc |a * ∑ i, x i * z i + c * ∑ i, y i * z i|
        ≤ a * |∑ i, x i * z i| + c * |∑ i, y i * z i| := by
          have := abs_add_le (a * ∑ i, x i * z i) (c * ∑ i, y i * z i)
          rwa [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc] at this
      _ ≤ a * ∑ i, b i * z i + c * ∑ i, b' i * z i := by
          gcongr
          · exact hx.2 z hz
          · exact hy.2 z hz

theorem convex_discrepancyBody (C : Set (Fin m → ℝ)) (b : Fin m → ℝ) :
    Convex ℝ (discrepancyBody C b) := by
  intro x hx y hy a c ha hc hac
  have h := discrepancyBody_combination C b b ha hc hac hx hy
  rwa [← add_smul, hac, one_smul] at h

theorem smul_add_discrepancyBody_subset (C : Set (Fin m → ℝ)) (b b' : Fin m → ℝ) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    l • discrepancyBody C b + (1 - l) • discrepancyBody C b' ⊆
      discrepancyBody C (l • b + (1 - l) • b') := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  exact discrepancyBody_combination C b b' hl0 (by linarith) (by ring) hx hy

theorem neg_mem_discrepancyBody {C : Set (Fin m → ℝ)} {b x : Fin m → ℝ}
    (hx : x ∈ discrepancyBody C b) : -x ∈ discrepancyBody C b := by
  refine ⟨fun i => by simpa using hx.1 i, fun z hz => ?_⟩
  have e : ∑ i, (-x) i * z i = -∑ i, x i * z i := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by simp
  rw [e, abs_neg]
  exact hx.2 z hz

theorem discrepancyBody_mono {C : Set (Fin m → ℝ)} (hC : IsNonnegCone C) {b b' : Fin m → ℝ}
    (hbb : ∀ i, b i ≤ b' i) : discrepancyBody C b ⊆ discrepancyBody C b' := by
  intro x hx
  refine ⟨hx.1, fun z hz => (hx.2 z hz).trans ?_⟩
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hbb i) (hC.nonneg z hz i)

theorem cube_subset_discrepancyBody {C : Set (Fin m → ℝ)} (hC : IsNonnegCone C) :
    Set.Icc (-1 : Fin m → ℝ) 1 ⊆ discrepancyBody C (fun _ => 1) := by
  intro x hx
  have hx1 : ∀ i, |x i| ≤ 1 := fun i => abs_le.mpr ⟨by simpa using hx.1 i, by simpa using hx.2 i⟩
  refine ⟨hx1, fun z hz => ?_⟩
  calc |∑ i, x i * z i| ≤ ∑ i, |x i * z i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 1 * z i := sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hC.nonneg z hz i)]
        exact mul_le_mul_of_nonneg_right (hx1 i) (hC.nonneg z hz i)

theorem supportFunction_nonneg {C : Set (Fin m → ℝ)} (hC : IsNonnegCone C) {l : Fin m → ℝ}
    (hl : ∀ i, 0 ≤ l i) (x : Fin m → ℝ) : 0 ≤ supportFunction (C ∩ Set.Iic l) x :=
  le_csSup (bddAbove_image_inter_Iic hC l x) ⟨0, ⟨hC.zero_mem, fun i => hl i⟩, by simp⟩

theorem supportFunction_le_add {C : Set (Fin m → ℝ)} (hC : IsNonnegCone C) {l : Fin m → ℝ}
    (hl : ∀ i, 0 ≤ l i) (x y : Fin m → ℝ) :
    supportFunction (C ∩ Set.Iic l) x ≤
      supportFunction (C ∩ Set.Iic l) y + ∑ i, l i * |x i - y i| := by
  refine csSup_le ⟨_, ⟨0, ⟨hC.zero_mem, fun i => hl i⟩, rfl⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 : ∑ i, y i * z i ≤ supportFunction (C ∩ Set.Iic l) y :=
    le_csSup (bddAbove_image_inter_Iic hC l y) ⟨z, hz, rfl⟩
  have h2 : ∑ i, x i * z i = ∑ i, y i * z i + ∑ i, (x i - y i) * z i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, (x i - y i) * z i ≤ ∑ i, l i * |x i - y i| := sum_le_sum fun i _ => by
    have hz0 := hC.nonneg z hz.1 i
    have hzl : z i ≤ l i := hz.2 i
    calc (x i - y i) * z i ≤ |x i - y i| * z i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hz0
      _ ≤ |x i - y i| * l i := mul_le_mul_of_nonneg_left hzl (abs_nonneg _)
      _ = l i * |x i - y i| := mul_comm _ _
  simp only at h1 ⊢
  linarith

theorem continuous_supportFunction {C : Set (Fin m → ℝ)} (hC : IsNonnegCone C)
    {l : Fin m → ℝ} (hl : ∀ i, 0 ≤ l i) : Continuous (supportFunction (C ∩ Set.Iic l)) := by
  refine (LipschitzWith.of_dist_le_mul (K := (∑ i, l i).toNNReal)
    fun x y => ?_).continuous
  rw [Real.dist_eq, Real.coe_toNNReal _ (sum_nonneg fun i _ => hl i)]
  have h1 := supportFunction_le_add hC hl x y
  have h2 := supportFunction_le_add hC hl y x
  have h3 : ∑ i, l i * |x i - y i| ≤ (∑ i, l i) * dist x y := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hl i)
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i
  have h4 : ∑ i, l i * |y i - x i| = ∑ i, l i * |x i - y i| :=
    sum_congr rfl fun i _ => by rw [abs_sub_comm]
  rw [abs_le]
  constructor <;> linarith

theorem convexOn_supportFunction {C : Set (Fin m → ℝ)} (hC : IsNonnegCone C) {l : Fin m → ℝ}
    (hl : ∀ i, 0 ≤ l i) : ConvexOn ℝ Set.univ (supportFunction (C ∩ Set.Iic l)) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
  refine csSup_le ⟨_, ⟨0, ⟨hC.zero_mem, fun i => hl i⟩, rfl⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 : ∑ i, x i * z i ≤ supportFunction (C ∩ Set.Iic l) x :=
    le_csSup (bddAbove_image_inter_Iic hC l x) ⟨z, hz, rfl⟩
  have h2 : ∑ i, y i * z i ≤ supportFunction (C ∩ Set.Iic l) y :=
    le_csSup (bddAbove_image_inter_Iic hC l y) ⟨z, hz, rfl⟩
  have e : ∑ i, (a • x + c • y) i * z i = a * ∑ i, x i * z i + c * ∑ i, y i * z i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [smul_eq_mul] at h1 h2 ⊢
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hc]

end B0088
