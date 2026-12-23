module

public import B0071.OneSite.Decomposition

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def segmentNumerator (m δ B t R A : ℝ) : ℝ :=
  -(m * R) + t * (A - m * δ) - t ^ 2 * (δ ^ 2 + B) / 2

noncomputable def segmentRatio (m δ B t R A : ℝ) : ℝ := segmentNumerator m δ B t R A / (m + t * δ)

noncomputable def segmentTerm (m δ B t R A : ℝ) : ℝ :=
  (m + t * δ) * gaussianPosPartMean (segmentRatio m δ B t R A)

noncomputable def segmentTermDeriv (m δ B t R A : ℝ) : ℝ :=
  δ * (phi (segmentRatio m δ B t R A) - (m + t * δ) * normalCdf (segmentRatio m δ B t R A)) +
    normalCdf (segmentRatio m δ B t R A) * (A - t * B)

noncomputable def segmentTermDeriv2 (m δ B t R A : ℝ) : ℝ :=
  -(normalCdf (segmentRatio m δ B t R A)) * (δ ^ 2 + B) +
    phi (segmentRatio m δ B t R A) / (m + t * δ) *
      ((segmentRatio m δ B t R A + (m + t * δ)) * δ - (A - t * B)) ^ 2

theorem hasDerivAt_segmentNumerator (m δ B t R A : ℝ) :
    HasDerivAt (fun s ↦ segmentNumerator m δ B s R A) (A - m * δ - t * (δ ^ 2 + B)) t := by
  have h := (((hasDerivAt_id' t).mul_const (A - m * δ)).sub
    (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const ((δ ^ 2 + B) / 2))).const_add (-(m * R))
  have e : (fun s ↦ segmentNumerator m δ B s R A) =
      fun s ↦ -(m * R) + (s * (A - m * δ) - s * s * ((δ ^ 2 + B) / 2)) := by
    funext s
    unfold segmentNumerator
    ring
  rw [e]
  convert h using 1
  ring

theorem hasDerivAt_segmentRatio {m δ B t R A : ℝ} (hu : m + t * δ ≠ 0) :
    HasDerivAt (fun s ↦ segmentRatio m δ B s R A)
      (((A - m * δ - t * (δ ^ 2 + B)) * (m + t * δ) - segmentNumerator m δ B t R A * δ) /
        (m + t * δ) ^ 2) t := by
  have hd : HasDerivAt (fun s ↦ m + s * δ) δ t := by
    simpa using ((hasDerivAt_id' t).mul_const δ).const_add m
  exact (hasDerivAt_segmentNumerator m δ B t R A).div hd hu

theorem hasDerivAt_segmentTerm {m δ B t R A : ℝ} (hu : m + t * δ ≠ 0) :
    HasDerivAt (fun s ↦ segmentTerm m δ B s R A) (segmentTermDeriv m δ B t R A) t := by
  have hd : HasDerivAt (fun s ↦ m + s * δ) δ t := by
    simpa using ((hasDerivAt_id' t).mul_const δ).const_add m
  have hu' : m + δ * t ≠ 0 := by rwa [mul_comm] at hu
  have hψ := (hasDerivAt_gaussianPosPartMean (segmentRatio m δ B t R A)).comp t
    (hasDerivAt_segmentRatio hu)
  refine (hd.mul hψ).congr_deriv ?_
  simp only [Function.comp_apply]
  unfold segmentTermDeriv gaussianPosPartMean segmentRatio
  field_simp
  ring

theorem hasDerivAt_segmentTermDeriv {m δ B t R A : ℝ} (hu : m + t * δ ≠ 0) :
    HasDerivAt (fun s ↦ segmentTermDeriv m δ B s R A) (segmentTermDeriv2 m δ B t R A) t := by
  have hd : HasDerivAt (fun s ↦ m + s * δ) δ t := by
    simpa using ((hasDerivAt_id' t).mul_const δ).const_add m
  have hu' : m + δ * t ≠ 0 := by rwa [mul_comm] at hu
  have hw := hasDerivAt_segmentRatio (B := B) (R := R) (A := A) hu
  have hφ := (hasDerivAt_phi (segmentRatio m δ B t R A)).comp t hw
  have hΦ := (hasDerivAt_normalCdf (segmentRatio m δ B t R A)).comp t hw
  have hL : HasDerivAt (fun s ↦ A - s * B) (-B) t := by
    simpa using ((hasDerivAt_id' t).mul_const B).const_sub A
  refine (((hφ.sub (hd.mul hΦ)).const_mul δ).add (hΦ.mul hL)).congr_deriv ?_
  simp only [Function.comp_apply]
  unfold segmentTermDeriv2 segmentRatio
  field_simp
  ring

theorem segmentTermDeriv2_smul (m δ B t R A c : ℝ) :
    segmentTermDeriv2 m (c * δ) (c ^ 2 * B) t R (c * A) =
      c ^ 2 * segmentTermDeriv2 m δ B (t * c) R A := by
  have e : segmentRatio m (c * δ) (c ^ 2 * B) t R (c * A) = segmentRatio m δ B (t * c) R A := by
    unfold segmentRatio segmentNumerator
    ring_nf
  unfold segmentTermDeriv2
  rw [e]
  have e2 : m + t * (c * δ) = m + t * c * δ := by ring
  rw [e2]
  ring

theorem reducedArg_segment {k : ℕ} (m δ t : ℝ) (η U : Fin (k + 1) → ℝ) :
    reducedArg m (m + t * δ) (fun j ↦ t * η j) U =
      segmentNumerator m δ (∑ j, η j ^ 2) t (maxAbs U) (∑ j, η j * U j) := by
  unfold reducedArg segmentNumerator
  simp only [mul_pow, mul_assoc, ← Finset.mul_sum]
  ring

theorem reducedGain_segment {k : ℕ} (m δ t : ℝ) (η : Fin (k + 1) → ℝ) :
    reducedGain m (m + t * δ) (fun j ↦ t * η j) =
      ∫ U, segmentTerm m δ (∑ j, η j ^ 2) t (maxAbs U) (∑ j, η j * U j) ∂gaussianPi (k + 1) := by
  unfold reducedGain segmentTerm segmentRatio
  simp_rw [reducedArg_segment]

theorem segment_scale_bounds {m δ s : ℝ} (hm : 0 < m) (hδ : |δ| ≤ m / 4) (hs : |s| ≤ 2) :
    m / 2 ≤ m + s * δ ∧ m + s * δ ≤ 3 * m / 2 := by
  have h : |s * δ| ≤ m / 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg s, abs_nonneg δ]
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem abs_segmentNumerator_le {m δ B s R A : ℝ} (hm : 0 < m) (hδ : |δ| ≤ m / 4) (hB0 : 0 ≤ B)
    (hB : B ≤ m ^ 2 / 16) (hs : |s| ≤ 2) (hR : 0 ≤ R) :
    |segmentNumerator m δ B s R A| ≤ (m + 2 + m ^ 2) * (1 + R + |A|) := by
  unfold segmentNumerator
  have h1 : |s * A| ≤ 2 * |A| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg A)
  have h2 : |s * (m * δ)| ≤ m ^ 2 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hm]
    have := mul_le_mul hs (mul_le_mul_of_nonneg_left hδ hm.le) (by positivity) (by norm_num)
    nlinarith
  have hδ2 : δ ^ 2 ≤ m ^ 2 / 16 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg δ]
  have hs2 : s ^ 2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg s]
  have h3 : 0 ≤ s ^ 2 * (δ ^ 2 + B) := by positivity
  have h4 : s ^ 2 * (δ ^ 2 + B) ≤ m ^ 2 / 2 := by nlinarith [sq_nonneg s]
  have hA := abs_nonneg A
  rw [abs_le]
  constructor
  · nlinarith [neg_abs_le (s * A), le_abs_self (s * (m * δ)), mul_nonneg hm.le hR]
  · nlinarith [le_abs_self (s * A), neg_abs_le (s * (m * δ)), mul_nonneg hm.le hR]

noncomputable def segmentRatioBound (m : ℝ) : ℝ := 2 * (m + 2 + m ^ 2) / m

noncomputable def segmentSlopeBound (m : ℝ) : ℝ := segmentRatioBound m * m / 4 + m ^ 2 / 2 + 1

theorem segmentRatioBound_nonneg {m : ℝ} (hm : 0 < m) : 0 ≤ segmentRatioBound m := by
  unfold segmentRatioBound
  positivity

theorem abs_segmentRatio_le {m δ B s R A : ℝ} (hm : 0 < m) (hδ : |δ| ≤ m / 4) (hB0 : 0 ≤ B)
    (hB : B ≤ m ^ 2 / 16) (hs : |s| ≤ 2) (hR : 0 ≤ R) :
    |segmentRatio m δ B s R A| ≤ segmentRatioBound m * (1 + R + |A|) := by
  obtain ⟨hu1, _⟩ := segment_scale_bounds hm hδ hs
  have hu : 0 < m + s * δ := by linarith
  have hc := abs_segmentNumerator_le (A := A) hm hδ hB0 hB hs hR
  unfold segmentRatio segmentRatioBound
  rw [abs_div, abs_of_pos hu]
  calc |segmentNumerator m δ B s R A| / (m + s * δ) ≤ |segmentNumerator m δ B s R A| / (m / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hu1
    _ ≤ (m + 2 + m ^ 2) * (1 + R + |A|) / (m / 2) :=
        div_le_div_of_nonneg_right hc (by linarith)
    _ = 2 * (m + 2 + m ^ 2) / m * (1 + R + |A|) := by
        field_simp

theorem abs_segmentTerm_le {m δ B s R A : ℝ} (hm : 0 < m) (hδ : |δ| ≤ m / 4) (hB0 : 0 ≤ B)
    (hB : B ≤ m ^ 2 / 16) (hs : |s| ≤ 2) (hR : 0 ≤ R) :
    |segmentTerm m δ B s R A| ≤ 3 * m / 2 * (1 + segmentRatioBound m) * (1 + R + |A|) := by
  obtain ⟨hu1, hu2⟩ := segment_scale_bounds hm hδ hs
  have hw := abs_segmentRatio_le (A := A) hm hδ hB0 hB hs hR
  have hψ := abs_gaussianPosPartMean_le (segmentRatio m δ B s R A)
  have hφ := phi_zero_lt_half
  have hG : 1 ≤ 1 + R + |A| := by linarith [abs_nonneg A]
  have hK := segmentRatioBound_nonneg hm
  unfold segmentTerm
  rw [abs_mul, abs_of_pos (by linarith : 0 < m + s * δ)]
  calc (m + s * δ) * |gaussianPosPartMean (segmentRatio m δ B s R A)| ≤
      3 * m / 2 * (1 + segmentRatioBound m * (1 + R + |A|)) :=
        mul_le_mul hu2 (by linarith) (abs_nonneg _) (by linarith)
    _ ≤ 3 * m / 2 * (1 + segmentRatioBound m) * (1 + R + |A|) := by nlinarith

theorem abs_segmentTermDeriv_le {m δ B s R A : ℝ} (hm : 0 < m) (hδ : |δ| ≤ m / 4) (hB0 : 0 ≤ B)
    (hB : B ≤ m ^ 2 / 16) (hs : |s| ≤ 2) (hR : 0 ≤ R) :
    |segmentTermDeriv m δ B s R A| ≤ (m * (1 + 3 * m / 2) / 4 + 1 + m ^ 2 / 8) * (1 + R + |A|) := by
  obtain ⟨hu1, hu2⟩ := segment_scale_bounds hm hδ hs
  set w := segmentRatio m δ B s R A
  have hΦ0 := normalCdf_nonneg w
  have hΦ1 := normalCdf_le_one w
  have hφ0 := phi_nonneg w
  have hφ1 := phi_le_one w
  have hA := abs_nonneg A
  unfold segmentTermDeriv
  have e1 : |δ * (phi w - (m + s * δ) * normalCdf w)| ≤ m / 4 * (1 + 3 * m / 2) := by
    rw [abs_mul]
    refine mul_le_mul hδ ?_ (abs_nonneg _) (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  have e2 : |normalCdf w * (A - s * B)| ≤ |A| + 2 * B := by
    rw [abs_mul, abs_of_nonneg hΦ0]
    have h1 : |A - s * B| ≤ |A| + 2 * B := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hB0]
      nlinarith [abs_nonneg s]
    nlinarith [abs_nonneg (A - s * B)]
  have e3 := abs_add_le (δ * (phi w - (m + s * δ) * normalCdf w)) (normalCdf w * (A - s * B))
  nlinarith [mul_nonneg hm.le hR]

theorem abs_segmentTermDeriv2_le {m δ B s R A : ℝ} (hm : 0 < m) (hδ : |δ| ≤ m / 4) (hB0 : 0 ≤ B)
    (hB : B ≤ m ^ 2 / 16) (hs : |s| ≤ 2) (hR : 0 ≤ R) :
    |segmentTermDeriv2 m δ B s R A| ≤
      (m ^ 2 / 8 + 2 * segmentSlopeBound m ^ 2 / m) * (1 + R + |A|) ^ 2 := by
  obtain ⟨hu1, hu2⟩ := segment_scale_bounds hm hδ hs
  have hu : 0 < m + s * δ := by linarith
  have hw := abs_segmentRatio_le (A := A) hm hδ hB0 hB hs hR
  set w := segmentRatio m δ B s R A
  set Γ := 1 + R + |A|
  have hG : 1 ≤ Γ := by simp only [Γ]; linarith [abs_nonneg A]
  have hK2 := segmentRatioBound_nonneg hm
  have hΦ0 := normalCdf_nonneg w
  have hΦ1 := normalCdf_le_one w
  have hφ0 := phi_nonneg w
  have hφ1 := phi_le_one w
  have hδ2 : δ ^ 2 ≤ m ^ 2 / 16 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg δ]
  set L := (w + (m + s * δ)) * δ - (A - s * B)
  have hL : |L| ≤ segmentSlopeBound m * Γ := by
    have h1 : |(w + (m + s * δ)) * δ| ≤ (segmentRatioBound m * Γ + 3 * m / 2) * (m / 4) := by
      rw [abs_mul]
      refine mul_le_mul ?_ hδ (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos hu]
      linarith
    have h2 : |A - s * B| ≤ |A| + m ^ 2 / 8 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hB0]
      nlinarith [abs_nonneg s]
    have h3 := abs_sub ((w + (m + s * δ)) * δ) (A - s * B)
    have hAG : |A| ≤ Γ := by simp only [Γ]; linarith
    unfold segmentSlopeBound
    nlinarith [mul_nonneg hK2 hm.le]
  have hL2 : L ^ 2 ≤ (segmentSlopeBound m * Γ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hL 2
  have hpu : phi w / (m + s * δ) ≤ 2 / m := by
    rw [div_le_div_iff₀ hu hm]
    nlinarith
  have hpu0 : 0 ≤ phi w / (m + s * δ) := div_nonneg hφ0 hu.le
  unfold segmentTermDeriv2
  have e1 : |-(normalCdf w) * (δ ^ 2 + B)| ≤ m ^ 2 / 8 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hΦ0, abs_of_nonneg (by positivity)]
    nlinarith
  have e2 : |phi w / (m + s * δ) * L ^ 2| ≤ 2 / m * (segmentSlopeBound m * Γ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hpu0, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hpu hL2 (sq_nonneg _) (by positivity)
  have e3 := abs_add_le (-(normalCdf w) * (δ ^ 2 + B)) (phi w / (m + s * δ) * L ^ 2)
  have hG2 : 1 ≤ Γ ^ 2 := by nlinarith
  have e4 : 2 / m * (segmentSlopeBound m * Γ) ^ 2 = 2 * segmentSlopeBound m ^ 2 / m * Γ ^ 2 := by
    field_simp
  nlinarith

end B0071
