module

public import B0198.Arithmetic.SmoothWeight

public section

namespace B0198.Arithmetic

open NumberField InfinitePlace mixedEmbedding Units.dirichletUnitTheorem
open MeasureTheory Bornology Metric Finset
open scoped Classical ContDiff

variable {K : Type*} [Field K] [NumberField K]
variable {W : ℝ → ℂ} {B : logSpace K → ℝ}

theorem signSet_negAt_eq_empty (s : RealSigns K) (x : mixedSpace K)
    (hx : mixedEmbedding.norm x ≠ 0) : signSet (negAt s x) = ∅ ↔ signSet x = s := by
  have he : signSet (negAt s x) = ∅ ↔ ∀ w, 0 < (negAt s x).1 w := by
    rw [Set.eq_empty_iff_forall_notMem]
    exact forall_congr' fun w => show ¬ (negAt s x).1 w ≤ 0 ↔ 0 < (negAt s x).1 w from not_le
  rw [he]
  constructor
  · intro h
    ext w
    have hh := h w
    change x.1 w ≤ 0 ↔ w ∈ s
    by_cases hw : w ∈ s
    · rw [negAt_apply_isReal_and_mem _ hw] at hh
      exact iff_of_true (neg_pos.mp hh).le hw
    · rw [negAt_apply_isReal_and_notMem _ hw] at hh
      exact iff_of_false hh.not_ge hw
  · rintro rfl w
    rw [negAt_signSet_apply_isReal]
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (by
      rw [← normAtPlace_apply_of_isReal w.property]
      exact mixedEmbedding.norm_ne_zero_iff.mp hx w.val))

theorem signedWeight_integral (B : logSpace K → ℝ) (h0 : W 0 = 0) (s : RealSigns K) :
    (∫ x, signedWeight B W s x) = ∫ x, signedWeight B W ∅ x := by
  have he (x : mixedSpace K) : signedWeight B W s x = signedWeight B W ∅ (negAt s x) := by
    rw [signedWeight, signedWeight, norm_negAt, logMap_eq_of_normAtPlace_eq
      (x := negAt s x) (y := x) (fun w => normAtPlace_negAt s x w)]
    by_cases hx : mixedEmbedding.norm x = 0
    · simp [hx, h0]
    simp only [signSet_negAt_eq_empty s x hx]
  simp_rw [he]
  exact volume_preserving_negAt.integral_comp (negAt s).toHomeomorph.measurableEmbedding _

theorem smoothLatticeEstimate {f : mixedSpace K → ℂ}
    (hs : IsBounded (Function.support f)) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ LatticeEstimate f (∫ x, f x) (n + 1) C := by
  have hc : HasCompactSupport f := hs.isCompact_closure
  obtain ⟨R, _, hR⟩ := hs.subset_closedBall_lt 0 0
  obtain ⟨D, hd, he⟩ := hc.exists_bound_iteratedFDeriv hf (n + 1)
  let V := volume.real (closedBall (0 : mixedSpace K) (R + 2))
  have hv : 0 ≤ V := measureReal_nonneg
  refine ⟨V * D + 1, by positivity, hs, ?_⟩
  intro L _ _ ρ hp hr h a
  exact (smoothLatticeSum L volume n hR hf hd (he _ le_rfl) hp.le hr h a).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hp.le _))

theorem smoothSignedEstimate (K : Type*) [Field K] [NumberField K] {A : ℝ}
    (hw : ContDiff ℝ ∞ W) (h0 : 0 ∉ tsupport W)
    (ha : 1 ≤ A) (hA : ∀ x, A < x → W x = 0) (n : ℕ) :
    ∃ (B : logSpace K → ℝ) (z : ℂ) (C : ℝ), 0 < C ∧ SignedEstimate B W z (n + 1) C := by
  obtain ⟨B, hb, hs, hi, hp⟩ := exists_logWeight K
  have hz := image_eq_zero_of_notMem_tsupport h0
  choose D hd he using fun s : RealSigns K =>
    smoothLatticeEstimate (signedWeight_bounded hs hz ha hA s) (smooth_signedWeight hb hw h0 s) n
  let C := (∑ s, D s) + 1
  refine ⟨B, ∫ x, signedWeight B W ∅ x, C, ?_, ?_, hi, hp, ?_⟩
  · exact add_pos_of_nonneg_of_pos (sum_nonneg fun s _ => (hd s).le) one_pos
  · exact (ZSpan.fundamentalDomain_isBounded _).subset hs
  intro s
  rw [← signedWeight_integral B hz s]
  refine ⟨(he s).1, ?_⟩
  intro L _ _ ρ hr hl h x
  have hu : D s ≤ C := (single_le_sum (f := D) (fun i _ => (hd i).le) (mem_univ s)).trans
    (le_add_of_nonneg_right zero_le_one)
  exact ((he s).2 L ρ hr hl h x).trans (mul_le_mul_of_nonneg_right hu (pow_nonneg hr.le _))

end B0198.Arithmetic
