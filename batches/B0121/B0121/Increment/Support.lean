module

public import B0121.Statements.Main
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bddAbove_inner_image {K : Set E} {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (g : E) :
    BddAbove ((fun x ↦ ⟪x, g⟫) '' K) :=
  ⟨R * ‖g‖, by
    rintro _ ⟨x, hx, rfl⟩
    exact (real_inner_le_norm x g).trans (mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg g))⟩

theorem inner_le_supportFunction {K : Set E} {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) {x : E}
    (hx : x ∈ K) (g : E) : ⟪x, g⟫ ≤ supportFunction K g :=
  le_csSup (bddAbove_inner_image hR g) ⟨x, hx, rfl⟩

theorem supportFunction_le {K : Set E} (hK : K.Nonempty) {g : E} {M : ℝ}
    (h : ∀ x ∈ K, ⟪x, g⟫ ≤ M) : supportFunction K g ≤ M :=
  csSup_le (hK.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem abs_supportFunction_sub_le {K : Set E} (hK : K.Nonempty) {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (g g' : E) :
    |supportFunction K g - supportFunction K g'| ≤ R * ‖g - g'‖ := by
  have h1 : ∀ a b : E, supportFunction K a ≤ supportFunction K b + R * ‖a - b‖ := by
    intro a b
    refine supportFunction_le hK fun x hx ↦ ?_
    have e : ⟪x, a⟫ = ⟪x, b⟫ + ⟪x, a - b⟫ := by rw [inner_sub_right]; ring
    rw [e]
    have h2 := inner_le_supportFunction hR hx b
    have h3 := (real_inner_le_norm x (a - b)).trans
      (mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg _))
    linarith
  rw [abs_le]
  constructor
  · have := h1 g' g
    rw [norm_sub_rev] at this
    linarith
  · linarith [h1 g g']

theorem continuous_supportFunction {K : Set E} (hK : K.Nonempty) {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) : Continuous (supportFunction K) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ hK.some_mem)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨R, hR0⟩) fun a b ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_supportFunction_sub_le hK hR a b

theorem abs_supportFunction_le {K : Set E} (hK : K.Nonempty) {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (g : E) : |supportFunction K g| ≤ R * ‖g‖ := by
  rw [abs_le]
  obtain ⟨x, hx⟩ := hK
  constructor
  · have h1 := inner_le_supportFunction hR hx g
    have h2 := neg_abs_le ⟪x, g⟫
    have h3 := (abs_real_inner_le_norm x g).trans
      (mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg g))
    linarith
  · exact supportFunction_le ⟨x, hx⟩ fun y hy ↦ (real_inner_le_norm y g).trans
      (mul_le_mul_of_nonneg_right (hR y hy) (norm_nonneg g))

theorem supportFunction_convexHull_insert {K : Set E} (hK : K.Nonempty) {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (p g : E) :
    supportFunction (convexHull ℝ (insert p K)) g = max (supportFunction K g) ⟪p, g⟫ := by
  set M := max (supportFunction K g) ⟪p, g⟫
  have hsub : convexHull ℝ (insert p K) ⊆ {y | ⟪y, g⟫ ≤ M} := by
    refine convexHull_min ?_ ?_
    · intro y hy
      rcases hy with rfl | hy
      · show _ ≤ M
        exact le_max_right _ _
      · show _ ≤ M
        exact (inner_le_supportFunction hR hy g).trans (le_max_left _ _)
    · intro a ha b hb s t hs ht hst
      simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
      have h1 : s * M + t * M = M := by rw [← add_mul, hst, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]
  have hne : (convexHull ℝ (insert p K)).Nonempty := ⟨p, subset_convexHull ℝ _ (mem_insert p K)⟩
  have hbdd : BddAbove ((fun x ↦ ⟪x, g⟫) '' convexHull ℝ (insert p K)) :=
    ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hsub hy⟩
  apply le_antisymm (supportFunction_le hne fun y hy ↦ hsub hy)
  apply max_le
  · refine supportFunction_le hK fun x hx ↦ ?_
    exact le_csSup hbdd ⟨x, subset_convexHull ℝ _ (mem_insert_of_mem p hx), rfl⟩
  · exact le_csSup hbdd ⟨p, subset_convexHull ℝ _ (mem_insert p K), rfl⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_supportFunction {K : Set E} (hK : K.Nonempty) {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) : Integrable (supportFunction K) (stdGaussian E) := by
  have hid : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
  refine (hid.norm.const_mul R).mono' (continuous_supportFunction hK hR).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_supportFunction_le hK hR g

theorem bodyIntrinsicVolume_insert_sub {K : Set E} (hK : K.Nonempty) {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (p : E) :
    bodyIntrinsicVolume (convexHull ℝ (insert p K)) - bodyIntrinsicVolume K =
      √(2 * π) * ∫ g, max (⟪p, g⟫ - supportFunction K g) 0 ∂stdGaussian E := by
  have hid : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
  have hI := integrable_supportFunction hK hR
  have hmax : Integrable (fun g ↦ max (supportFunction K g) ⟪p, g⟫) (stdGaussian E) :=
    hI.sup (hid.const_inner p)
  have hhull : Integrable (supportFunction (convexHull ℝ (insert p K))) (stdGaussian E) :=
    hmax.congr (ae_of_all _ fun g ↦ (supportFunction_convexHull_insert hK hR p g).symm)
  rw [bodyIntrinsicVolume, bodyIntrinsicVolume, ← mul_sub, ← integral_sub hhull hI]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  beta_reduce
  rw [supportFunction_convexHull_insert hK hR]
  rcases le_total (supportFunction K g) ⟪p, g⟫ with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
  · rw [max_eq_left h, max_eq_right (by linarith), sub_self]

end B0121
