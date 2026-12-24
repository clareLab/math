module

public import B0095.Residues

@[expose] public section

noncomputable section

namespace B0095

open Complex Set Filter Topology MeasureTheory B0072

theorem norm_mellinKernel_le_inv_sq {w : ℂ} (hw : w.im ≠ 0) :
    ‖mellinKernel w‖ ≤ 1 / w.im ^ 2 := by
  have h1 : |w.im| ≤ ‖w + 1 / 2‖ := by
    have := abs_im_le_norm (w + 1 / 2)
    simpa using this
  have h2 : |w.im| ≤ ‖3 / 2 - w‖ := by
    have := abs_im_le_norm (3 / 2 - w)
    simpa using this
  have hv : 0 < |w.im| := abs_pos.mpr hw
  rw [mellinKernel, norm_div, norm_one, norm_mul,
    div_le_div_iff₀ (mul_pos (hv.trans_le h1) (hv.trans_le h2)) (by positivity)]
  calc 1 * w.im ^ 2 = |w.im| * |w.im| := by rw [one_mul, ← sq_abs, sq]
    _ ≤ ‖w + 1 / 2‖ * ‖3 / 2 - w‖ := mul_le_mul h1 h2 hv.le (norm_nonneg _)
    _ = 1 * (‖w + 1 / 2‖ * ‖3 / 2 - w‖) := (one_mul _).symm

theorem re_eq_half_of_strip {ρ : ℂ} (h0 : riemannZeta ρ = 0) (h1 : 0 < ρ.re) (h2 : ρ.re < 1) :
    ρ.re = 1 / 2 := by
  refine Theorems.riemannHypothesis ρ h0 ?_ ?_
  · rintro ⟨n, hn⟩
    rw [hn] at h1
    simp at h1
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rintro rfl
    simp at h2

theorem strip_of_zero {ρ : ℂ} (h1 : -(3 / 4) ≤ ρ.re) (h0 : riemannZeta ρ = 0) :
    0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_re_nonpos (by linarith) h h0
  · by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h h0

def rectLow (T : ℝ) : ℂ := (-(3 / 4) : ℂ) - T * I

def rectHigh (T : ℝ) : ℂ := (5 / 4 : ℂ) + T * I

theorem rectLow_re (T : ℝ) : (rectLow T).re = -(3 / 4) := by simp [rectLow]

theorem rectLow_im (T : ℝ) : (rectLow T).im = -T := by simp [rectLow]

theorem rectHigh_re (T : ℝ) : (rectHigh T).re = 5 / 4 := by simp [rectHigh]

theorem rectHigh_im (T : ℝ) : (rectHigh T).im = T := by simp [rectHigh]

theorem mem_rect {T : ℝ} (hT : 0 ≤ T) (s : ℂ) :
    s ∈ Rectangle (rectLow T) (rectHigh T) ↔
      -(3 / 4) ≤ s.re ∧ s.re ≤ 5 / 4 ∧ -T ≤ s.im ∧ s.im ≤ T := by
  rw [mem_Rect (by rw [rectLow_re, rectHigh_re]; norm_num)
    (by rw [rectLow_im, rectHigh_im]; linarith), rectLow_re, rectLow_im, rectHigh_re, rectHigh_im]

theorem rect_zeros_finite (T : ℝ) :
    (Rectangle (rectLow T) (rectHigh T) ∩ riemannZetaZeros).Finite :=
  (IsCompact.reProdIm isCompact_uIcc isCompact_uIcc).inter_riemannZetaZeros_finite

def rectZeros (T : ℝ) : Finset ℂ := (rect_zeros_finite T).toFinset

theorem mem_rectZeros {T : ℝ} (hT : 0 ≤ T) {ρ : ℂ} :
    ρ ∈ rectZeros T ↔
      (-(3 / 4) ≤ ρ.re ∧ ρ.re ≤ 5 / 4 ∧ -T ≤ ρ.im ∧ ρ.im ≤ T) ∧ riemannZeta ρ = 0 := by
  rw [rectZeros, Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_rect hT, mem_riemannZetaZeros]

theorem rectangle_identity {x t T : ℝ} (hx : 0 < x) (hT : |t| + 1 < T)
    (hgood : ∀ s : ℂ, -(3 / 4) ≤ s.re → s.re ≤ 5 / 4 → |s.im| = T → riemannZeta s ≠ 0) :
    RectangleIntegral (explicitIntegrand x t) (rectLow T) (rectHigh T) =
      2 * Real.pi * I * (explicitFactor x t 1 +
        -logDeriv riemannZeta (leftPole t) * (x : ℂ) ^ (-(1 / 2) : ℂ) / 2 -
        (x : ℂ) ^ ((1 / 2 : ℂ) - t * I) * ∑ ρ ∈ rectZeros T, zeroTerm x t ρ) := by
  classical
  have hT0 : 0 ≤ T := by linarith [abs_nonneg t]
  have htT : |t| < T := by linarith
  have hTpos : 0 < T := by linarith [abs_nonneg t]
  have hlre : (leftPole t).re = -(1 / 2) := by simp [leftPole]
  have hlim : (leftPole t).im = t := by simp [leftPole]
  set h := explicitIntegrand x t with hh
  set R := Rectangle (rectLow T) (rectHigh T) with hR
  set Q : Finset ℂ := insert 1 (insert (leftPole t) (rectZeros T)) with hQ
  have hloc : ∀ s ∈ R, MeromorphicAt h s ∧ (-1 : ℤ) ≤ meromorphicOrderAt h s ∧
      (meromorphicOrderAt h s < 0 → s ∈ Q) := by
    intro s hs
    have hs' := (mem_rect hT0 s).mp hs
    by_cases h1 : s = 1
    · subst h1
      obtain ⟨a, b, -⟩ := residue_explicitIntegrand_one (t := t) hx
      exact ⟨a, b, fun _ => Finset.mem_insert_self _ _⟩
    by_cases h2 : s = leftPole t
    · subst h2
      obtain ⟨a, b, -⟩ := residue_explicitIntegrand_leftPole (t := t) hx
      exact ⟨a, b, fun _ => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    by_cases h0 : riemannZeta s = 0
    · obtain ⟨a, b, -⟩ := residue_explicitIntegrand_zero (t := t) hx h1 h2 (by linarith [hs'.2.1])
      refine ⟨a, b, fun _ => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)⟩
      exact (mem_rectZeros hT0).mpr ⟨hs', h0⟩
    · have han := analyticAt_explicitIntegrand hx h1 h0 h2 (by linarith [hs'.2.1])
      refine ⟨han.meromorphicAt, le_trans (by exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0))
        han.meromorphicOrderAt_nonneg, fun hlt => ?_⟩
      exact absurd han.meromorphicOrderAt_nonneg (not_le.mpr hlt)
  have hborder : ∀ s ∈ RectangleBorder (rectLow T) (rectHigh T), 0 ≤ meromorphicOrderAt h s := by
    intro s hs
    have hsR := rectangleBorder_subset_rectangle _ _ hs
    have hs' := (mem_rect hT0 s).mp hsR
    have hcase : s.im = -T ∨ s.re = -(3 / 4) ∨ s.im = T ∨ s.re = 5 / 4 := by
      simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, rectLow_re,
        rectLow_im, rectHigh_re, rectHigh_im] at hs
      rcases hs with ((⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩) | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have h1 : s ≠ 1 := by
      rintro rfl
      simp only [one_im, one_re] at hcase
      rcases hcase with h | h | h | h <;> [linarith; norm_num at h; linarith; norm_num at h]
    have h2 : s ≠ leftPole t := by
      rintro rfl
      rw [hlre, hlim] at hcase
      rcases hcase with h | h | h | h
      · have := neg_abs_le t
        linarith
      · norm_num at h
      · have := le_abs_self t
        linarith
      · norm_num at h
    have h0 : riemannZeta s ≠ 0 := by
      rcases hcase with h | h | h | h
      · exact hgood s hs'.1 hs'.2.1 (by rw [h, abs_neg, abs_of_nonneg hT0])
      · exact riemannZeta_ne_zero_of_re_nonpos (by rw [h]; norm_num) (by rw [h]; norm_num)
      · exact hgood s hs'.1 hs'.2.1 (by rw [h, abs_of_nonneg hT0])
      · exact riemannZeta_ne_zero_of_one_le_re (by rw [h]; norm_num)
    exact (analyticAt_explicitIntegrand hx h1 h0 h2
      (by linarith [hs'.2.1])).meromorphicOrderAt_nonneg
  have hP : (R ∩ {s | meromorphicOrderAt h s < 0}) ⊆ ↑Q := fun s hs => (hloc s hs.1).2.2 hs.2
  have hpol : (R ∩ {s | meromorphicOrderAt h s < 0}).Finite := Q.finite_toSet.subset hP
  have hdisj : Disjoint (RectangleBorder (rectLow T) (rectHigh T))
      {s | meromorphicOrderAt h s < 0} := by
    rw [Set.disjoint_left]
    intro s hs hp
    exact absurd (hborder s hs) (not_le.mpr hp)
  have hre : (rectLow T).re ≤ (rectHigh T).re := by rw [rectLow_re, rectHigh_re]; norm_num
  have him : (rectLow T).im ≤ (rectHigh T).im := by rw [rectLow_im, rectHigh_im]; linarith
  have hj := RectangleIntegral'_eq_sumResiduesIn hre him (fun s hs => (hloc s hs).1) hdisj hpol
    (fun s hs => (hloc s hs).2.1)
  have hQR : ∀ s ∈ Q, s ∈ R := by
    intro s hs
    rw [mem_rect hT0]
    rcases Finset.mem_insert.mp hs with rfl | hs
    · simp only [one_re, one_im]
      refine ⟨by norm_num, by norm_num, by linarith, hT0⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · rw [hlre, hlim]
      refine ⟨by norm_num, by norm_num, ?_, ?_⟩
      · linarith [neg_abs_le t]
      · linarith [le_abs_self t]
    · exact ((mem_rectZeros hT0).mp hs).1
  have hr : sumResiduesIn h (R ∩ {s | meromorphicOrderAt h s < 0}) = ∑ s ∈ Q, residue h s := by
    unfold sumResiduesIn
    have hsum := Finset.tsum_subtype' hpol.toFinset (fun s => residue h s)
    rw [hpol.coe_toFinset] at hsum
    rw [hsum]
    apply Finset.sum_subset
    · intro s hs
      exact hP (hpol.mem_toFinset.mp hs)
    · intro s hsQ hn
      apply residue_of_nonneg_order (hloc s (hQR s hsQ)).1
      apply not_lt.mp
      intro hp
      exact hn (hpol.mem_toFinset.mpr ⟨hQR s hsQ, hp⟩)
  have hl0 : riemannZeta (leftPole t) ≠ 0 :=
    riemannZeta_ne_zero_of_re_nonpos (by rw [hlre]; norm_num) (by rw [hlre]; norm_num)
  have h1Q : (1 : ℂ) ∉ insert (leftPole t) (rectZeros T) := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · have := congrArg Complex.re h
      rw [one_re, hlre] at this
      norm_num at this
    · exact riemannZeta_one_ne_zero ((mem_rectZeros hT0).mp h).2
  have hlQ : leftPole t ∉ rectZeros T := fun hm => hl0 ((mem_rectZeros hT0).mp hm).2
  have hzr : ∀ ρ ∈ rectZeros T, residue h ρ =
      -((x : ℂ) ^ ((1 / 2 : ℂ) - t * I) * zeroTerm x t ρ) := by
    intro ρ hρ
    obtain ⟨hρR, hρ0⟩ := (mem_rectZeros hT0).mp hρ
    obtain ⟨hs1, hs2⟩ := strip_of_zero hρR.1 hρ0
    have hhalf := re_eq_half_of_strip hρ0 hs1 hs2
    have hρ1 : ρ ≠ 1 := fun e => riemannZeta_one_ne_zero (e ▸ hρ0)
    have hρl : ρ ≠ leftPole t := fun e => hl0 (e ▸ hρ0)
    have hw : zeroWeight ρ = (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      simp [zeroWeight, hs1, hs2]
    rw [(residue_explicitIntegrand_zero hx hρ1 hρl (by linarith)).2.2, explicitFactor_zero hx hhalf,
      zeroTerm, hw]
    push_cast
    ring
  rw [hr, Finset.sum_insert h1Q, Finset.sum_insert hlQ, (residue_explicitIntegrand_one hx).2.2,
    (residue_explicitIntegrand_leftPole hx).2.2, Finset.sum_congr rfl hzr,
    Finset.sum_neg_distrib, ← Finset.mul_sum] at hj
  have hc : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  change (1 / (2 * Real.pi * I)) • RectangleIntegral h _ _ = _ at hj
  rw [smul_eq_mul] at hj
  calc RectangleIntegral h (rectLow T) (rectHigh T) =
      (2 * Real.pi * I) *
        ((1 / (2 * Real.pi * I)) * RectangleIntegral h (rectLow T) (rectHigh T)) := by
        field_simp
    _ = _ := by
        rw [hj]
        ring

end B0095
