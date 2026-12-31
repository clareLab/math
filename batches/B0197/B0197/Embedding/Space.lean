module

public import B0197.Embedding.Tests
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

namespace B0197

open Statements MeasureTheory Topology

noncomputable section

variable {k : ℕ}

theorem norm_synthesis_sub_le (hk : 0 < k) (a : testBall k) (x y : Heis k) :
    ‖synthesis a.1 y - synthesis a.1 x‖ ≤ heisDist x y := by
  obtain ⟨M, hM0, hM1, hM⟩ := a.2
  have h := norm_sub_le_heisDist hk (synthesis a.1) hM0 hM x y
  have hM1' : M ≤ 1 := by linarith [Real.sqrt_nonneg (testNormSq a.1)]
  exact h.trans (by
    have := heisDist_nonneg x y
    nlinarith)

def evaluation (hk : 0 < k) (x : Heis k) : lp (fun _ : testBall k => ℝ) ⊤ :=
  ⟨fun a => synthesis a.1 x - synthesis a.1 1, memℓp_infty_iff.2 ⟨heisDist 1 x, by
    rintro _ ⟨a, rfl⟩
    exact norm_synthesis_sub_le hk a 1 x⟩⟩

theorem evaluation_apply (hk : 0 < k) (x : Heis k) (a : testBall k) :
    evaluation hk x a = synthesis a.1 x - synthesis a.1 1 := rfl

theorem norm_evaluation_sub_le (hk : 0 < k) (x y : Heis k) :
    ‖evaluation hk x - evaluation hk y‖ ≤ heisDist x y := by
  refine lp.norm_le_of_forall_le (heisDist_nonneg x y) fun a => ?_
  rw [lp.coeFn_sub, Pi.sub_apply, evaluation_apply, evaluation_apply,
    show synthesis a.1 x - synthesis a.1 1 - (synthesis a.1 y - synthesis a.1 1) =
      synthesis a.1 x - synthesis a.1 y by ring, ← norm_neg, neg_sub]
  exact norm_synthesis_sub_le hk a x y

theorem exists_lower_bound (hk : 0 < k) : ∃ c : ℝ, 0 < c ∧ ∀ x y : Heis k,
    c * heisDist x y ≤ ‖evaluation hk x - evaluation hk y‖ := by
  obtain ⟨K, hK0, hK⟩ := norm_bumpL2_sub_le hk
  set β := bumpNorm k
  have hβ : 0 < β := bumpNorm_pos
  refine ⟨β / (2 * (1 + K)), by positivity, fun x y => ?_⟩
  rcases (heisDist_nonneg x y).eq_or_lt with hd | hd
  · rw [← hd, mul_zero]
    exact norm_nonneg _
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hd one_lt_two
  set j : ℤ := -n
  have hsc : scale j = 2 ^ n := by rw [scale, neg_neg]
  have hr := scale_pos j
  set c : ℝ := 1 / (β * (1 + K))
  have hc : 0 < c := by positivity
  set a : Test k := Finsupp.single j (c • bumpL2 j x)
  have hsynth : ∀ g, synthesis a g = scale j * c * inner ℝ (bumpL2 j g) (bumpL2 j x) := by
    intro g
    rw [synthesis_single, inner_smul_right]
    ring
  have hnorm : √(testNormSq a) = c * β := by
    rw [testNormSq_single, norm_smul, norm_bumpL2, Real.norm_eq_abs, abs_of_pos hc,
      Real.sqrt_sq (by positivity)]
  have ha : a ∈ testBall k := by
    refine ⟨c * β * K, by positivity, ?_, fun g p => ?_⟩
    · rw [hnorm]
      have : c * β * (1 + K) = 1 := by
        simp only [c]
        field_simp
      nlinarith
    · rw [hsynth, hsynth, ← mul_sub, ← inner_sub_left, norm_mul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have h1 := abs_real_inner_le_norm (bumpL2 j (g * horiz p) - bumpL2 j g) (bumpL2 j x)
      rw [norm_bumpL2] at h1
      have h2 := hK j g (horiz p)
      have h3 : heisDist 1 (horiz p) ≤ horizNorm p := by
        simpa using heisDist_mul_horiz_le 1 p
      have h4 : ‖bumpL2 j (g * horiz p) - bumpL2 j g‖ ≤ K * ((scale j)⁻¹ * horizNorm p) :=
        h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
          (inv_nonneg.2 hr.le)) hK0)
      rw [Real.norm_eq_abs]
      calc scale j * c * |inner ℝ (bumpL2 j (g * horiz p) - bumpL2 j g) (bumpL2 j x)| ≤
            scale j * c * (‖bumpL2 j (g * horiz p) - bumpL2 j g‖ * β) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ scale j * c * (K * ((scale j)⁻¹ * horizNorm p) * β) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hβ.le) (by positivity)
        _ = c * β * K * horizNorm p := by
            field_simp
  have hval : synthesis a x - synthesis a y = scale j * c * β ^ 2 := by
    rw [hsynth, hsynth, real_inner_self_eq_norm_sq, norm_bumpL2,
      inner_bumpL2_eq_zero hk (by rw [hsc]; exact hn1)]
    ring
  have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (evaluation hk x - evaluation hk y)
    ⟨a, ha⟩
  rw [lp.coeFn_sub, Pi.sub_apply, evaluation_apply, evaluation_apply,
    show synthesis a x - synthesis a 1 - (synthesis a y - synthesis a 1) =
      synthesis a x - synthesis a y by ring, hval, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hle
  refine le_trans ?_ hle
  have h2r : heisDist x y < 2 * scale j := by
    rw [hsc]
    rw [zpow_add_one₀ two_ne_zero] at hn2
    linarith
  have : scale j * c * β ^ 2 = scale j * β / (1 + K) := by
    simp only [c]
    field_simp
  rw [this, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 := mul_lt_mul_of_pos_left h2r (show 0 < β * (1 + K) by positivity)
  nlinarith

def evaluationSpan (k : ℕ) (hk : 0 < k) : Submodule ℝ (lp (fun _ : testBall k => ℝ) ⊤) :=
  (Submodule.span ℝ (Set.range (evaluation hk))).topologicalClosure

instance (hk : 0 < k) : CompleteSpace (evaluationSpan k hk) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem continuous_evaluation (hk : 0 < k) : Continuous (evaluation hk) := by
  rw [continuous_iff_continuousAt]
  intro g
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun g' => norm_nonneg _) (fun g' => ?_) (tendsto_heisDist_right hk g)
  rw [← norm_neg, neg_sub]
  exact norm_evaluation_sub_le hk g g'

instance (hk : 0 < k) : TopologicalSpace.SeparableSpace (evaluationSpan k hk) := by
  have h : TopologicalSpace.IsSeparable (evaluationSpan k hk : Set (lp (fun _ : testBall k => ℝ)
      ⊤)) := by
    rw [evaluationSpan, Submodule.topologicalClosure_coe]
    exact ((TopologicalSpace.isSeparable_range (continuous_evaluation hk)).span).closure
  exact h.separableSpace

theorem groupEmbeds_evaluationSpan (hk : 0 < k) : GroupEmbeds k (evaluationSpan k hk) := by
  obtain ⟨c, hc, hlow⟩ := exists_lower_bound hk
  refine ⟨fun x => ⟨evaluation hk x, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨x, rfl⟩)⟩, c, 1, hc, fun x y => ⟨?_, ?_⟩⟩
  · exact hlow x y
  · rw [one_mul]
    exact norm_evaluation_sub_le hk x y

end

end B0197
