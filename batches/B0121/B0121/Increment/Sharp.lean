module

public import B0121.Increment.Bound
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def truncatedCone (e₁ : E) (ε δ : ℝ) : Set E :=
  {v | -δ ≤ ⟪e₁, v⟫ ∧ ⟪e₁, v⟫ ≤ 1 ∧ ‖v - ⟪e₁, v⟫ • e₁‖ ≤ ε * (⟪e₁, v⟫ + δ)}

def polarSet (C : Set E) : Set E := {x | ∀ v ∈ C, ⟪x, v⟫ ≤ 1}

theorem inner_smul_add_smul {e₁ : E} (he : ‖e₁‖ = 1) (w : E) (a b : ℝ) :
    ⟪e₁, a • w + b • e₁⟫ = a * ⟪e₁, w⟫ + b := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he]
  ring

theorem sub_inner_smul_smul_add {e₁ : E} (he : ‖e₁‖ = 1) (w : E) (a b : ℝ) :
    a • w + b • e₁ - ⟪e₁, a • w + b • e₁⟫ • e₁ = a • (w - ⟪e₁, w⟫ • e₁) := by
  rw [inner_smul_add_smul he, smul_sub, smul_smul, add_smul]
  abel

theorem inner_sub_inner_smul {e₁ : E} (he : ‖e₁‖ = 1) (v : E) :
    ⟪v - ⟪e₁, v⟫ • e₁, e₁⟫ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, real_inner_comm]
  ring

theorem norm_sq_eq_inner_sq_add {e₁ : E} (he : ‖e₁‖ = 1) (v : E) :
    ‖v‖ ^ 2 = ⟪e₁, v⟫ ^ 2 + ‖v - ⟪e₁, v⟫ • e₁‖ ^ 2 := by
  have h1 : ⟪v - ⟪e₁, v⟫ • e₁, ⟪e₁, v⟫ • e₁⟫ = 0 := by
    rw [real_inner_smul_right, inner_sub_inner_smul he, mul_zero]
  have h2 := norm_add_sq_real (v - ⟪e₁, v⟫ • e₁) (⟪e₁, v⟫ • e₁)
  rw [sub_add_cancel, h1, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs] at h2
  linarith

theorem norm_sub_inner_smul_le {e₁ : E} (he : ‖e₁‖ = 1) (v : E) :
    ‖v - ⟪e₁, v⟫ • e₁‖ ≤ ‖v‖ := by
  have h := norm_sq_eq_inner_sq_add he v
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg ⟪e₁, v⟫])

theorem abs_inner_le_norm_of_unit {e₁ : E} (he : ‖e₁‖ = 1) (v : E) : |⟪e₁, v⟫| ≤ ‖v‖ := by
  have := abs_real_inner_le_norm e₁ v
  rwa [he, one_mul] at this

theorem truncatedCone_mono {e₁ : E} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    truncatedCone e₁ ε 0 ⊆ truncatedCone e₁ ε δ := by
  rintro v ⟨h1, h2, h3⟩
  refine ⟨by linarith, h2, h3.trans ?_⟩
  nlinarith

theorem norm_lt_two_of_mem {e₁ : E} (he : ‖e₁‖ = 1) {ε δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hδ1 : δ ≤ 1 / 2) {v : E} (hv : v ∈ truncatedCone e₁ ε δ) : ‖v‖ < 2 := by
  obtain ⟨h1, h2, h3⟩ := hv
  have hn := norm_sq_eq_inner_sq_add he v
  have hw0 := norm_nonneg (v - ⟪e₁, v⟫ • e₁)
  have hw : ‖v - ⟪e₁, v⟫ • e₁‖ ≤ 3 / 4 := by nlinarith
  have ht : ⟪e₁, v⟫ ^ 2 ≤ 1 := by nlinarith
  have : ‖v‖ ^ 2 < 2 ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this

theorem mem_of_norm_lt {e₁ : E} (he : ‖e₁‖ = 1) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) {v : E} (hv : ‖v‖ < ε * δ / 2) :
    v ∈ truncatedCone e₁ ε δ := by
  have ht := abs_inner_le_norm_of_unit he v
  have hw := norm_sub_inner_smul_le he v
  rw [abs_le] at ht
  have hεδ : ε * δ / 2 ≤ δ / 4 := by nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  have : ε * δ / 2 ≤ ε * (⟪e₁, v⟫ + δ) := by nlinarith
  linarith

theorem mem_truncatedCone_zero_of_norm_lt {e₁ : E} (he : ‖e₁‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) {v : E} (hv : ‖v - (1 / 2 : ℝ) • e₁‖ < ε / 8) :
    v ∈ truncatedCone e₁ ε 0 := by
  set u := v - (1 / 2 : ℝ) • e₁
  have hvu : v = (1 : ℝ) • u + (1 / 2 : ℝ) • e₁ := by rw [one_smul, sub_add_cancel]
  have ht := abs_inner_le_norm_of_unit he u
  have hw := norm_sub_inner_smul_le he u
  rw [abs_le] at ht
  have e1 := inner_smul_add_smul he u 1 (1 / 2)
  have e2 := sub_inner_smul_smul_add he u 1 (1 / 2)
  rw [← hvu] at e1 e2
  rw [one_smul] at e2
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    linarith
  · rw [e1]
    linarith
  · rw [e2, e1, add_zero]
    nlinarith

theorem homothety_eq {e₁ : E} (δ : ℝ) (w : E) :
    AffineMap.homothety e₁ (1 + δ) w = (1 + δ) • w + (-δ) • e₁ := by
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_sub, add_smul, one_smul,
    neg_smul]
  abel

theorem truncatedCone_eq_image {e₁ : E} (he : ‖e₁‖ = 1) {ε δ : ℝ} (hδ : 0 ≤ δ) :
    truncatedCone e₁ ε δ = AffineMap.homothety e₁ (1 + δ) '' truncatedCone e₁ ε 0 := by
  have hδ1 : 0 < 1 + δ := by linarith
  ext v
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(1 + δ)⁻¹ • v + ((1 + δ)⁻¹ * δ) • e₁, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [inner_smul_add_smul he]
      have : 0 ≤ (1 + δ)⁻¹ * (⟪e₁, v⟫ + δ) := mul_nonneg (inv_nonneg.2 hδ1.le) (by linarith)
      linarith [show (1 + δ)⁻¹ * ⟪e₁, v⟫ + (1 + δ)⁻¹ * δ = (1 + δ)⁻¹ * (⟪e₁, v⟫ + δ) by ring]
    · rw [inner_smul_add_smul he, ← mul_add, inv_mul_le_iff₀ hδ1]
      linarith
    · rw [sub_inner_smul_smul_add he, inner_smul_add_smul he, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hδ1), add_zero, ← mul_add]
      calc (1 + δ)⁻¹ * ‖v - ⟪e₁, v⟫ • e₁‖ ≤ (1 + δ)⁻¹ * (ε * (⟪e₁, v⟫ + δ)) :=
            mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hδ1.le)
        _ = ε * ((1 + δ)⁻¹ * (⟪e₁, v⟫ + δ)) := by ring
    · rw [homothety_eq, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hδ1.ne', one_smul,
        ← mul_assoc, mul_inv_cancel₀ hδ1.ne', one_mul, add_assoc, ← add_smul, add_neg_cancel,
        zero_smul, add_zero]
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    rw [homothety_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [inner_smul_add_smul he]
      nlinarith
    · rw [inner_smul_add_smul he]
      nlinarith
    · rw [sub_inner_smul_smul_add he, inner_smul_add_smul he, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ1]
      rw [add_zero] at h3
      calc (1 + δ) * ‖w - ⟪e₁, w⟫ • e₁‖ ≤ (1 + δ) * (ε * ⟪e₁, w⟫) :=
            mul_le_mul_of_nonneg_left h3 hδ1.le
        _ = ε * ((1 + δ) * ⟪e₁, w⟫ + -δ + δ) := by ring

theorem mem_polarSet_one {e₁ : E} {ε δ : ℝ} : e₁ ∈ polarSet (truncatedCone e₁ ε δ) :=
  fun _ hv ↦ hv.2.1

theorem mem_polarSet_neg {e₁ : E} {ε δ : ℝ} (hδ : 0 < δ) :
    (-(1 / δ)) • e₁ ∈ polarSet (truncatedCone e₁ ε δ) := by
  intro v hv
  rw [real_inner_smul_left]
  have h := hv.1
  have : -(1 / δ) * ⟪e₁, v⟫ = -⟪e₁, v⟫ / δ := by ring
  rw [this, div_le_one hδ]
  linarith

theorem mem_polarSet_side {e₁ : E} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {w : E}
    (hw : w ≠ 0) (hwe : ⟪w, e₁⟫ = 0) :
    (ε * δ)⁻¹ • (‖w‖⁻¹ • w - ε • e₁) ∈ polarSet (truncatedCone e₁ ε δ) := by
  intro v hv
  obtain ⟨_, _, h3⟩ := hv
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : ⟪w, v⟫ = ⟪w, v - ⟪e₁, v⟫ • e₁⟫ := by
    rw [inner_sub_right, real_inner_smul_right, hwe, mul_zero, sub_zero]
  have h2 : ⟪w, v⟫ ≤ ‖w‖ * (ε * (⟪e₁, v⟫ + δ)) := by
    rw [h1]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h3 hn.le)
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inv_mul_le_iff₀ (by positivity), mul_one]
  have h4 : ‖w‖⁻¹ * ⟪w, v⟫ ≤ ε * (⟪e₁, v⟫ + δ) := by
    rw [inv_mul_le_iff₀ hn]
    exact h2
  linarith

theorem mem_truncatedCone_of_polar {e₁ : E} (he : ‖e₁‖ = 1) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) {x : E} (hx : ∀ y ∈ polarSet (truncatedCone e₁ ε δ), ⟪y, x⟫ ≤ 1) :
    x ∈ truncatedCone e₁ ε δ := by
  have ht1 : ⟪e₁, x⟫ ≤ 1 := hx _ mem_polarSet_one
  have ht0 : -δ ≤ ⟪e₁, x⟫ := by
    have h := hx _ (mem_polarSet_neg (ε := ε) hδ)
    rw [real_inner_smul_left] at h
    have : -(1 / δ) * ⟪e₁, x⟫ = -⟪e₁, x⟫ / δ := by ring
    rw [this, div_le_one hδ] at h
    linarith
  refine ⟨ht0, ht1, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set w := x - ⟪e₁, x⟫ • e₁
  have hpos : 0 ≤ ε * (⟪e₁, x⟫ + δ) := mul_nonneg hε.le (by linarith)
  have hw : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlt
    linarith
  have hwe : ⟪w, e₁⟫ = 0 := inner_sub_inner_smul he x
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h := hx _ (mem_polarSet_side hε hδ hw hwe)
  have hwx : ⟪w, x⟫ = ‖w‖ ^ 2 := by
    have : x = w + ⟪e₁, x⟫ • e₁ := by rw [sub_add_cancel]
    conv_lhs => rw [this]
    rw [inner_add_right, real_inner_smul_right, hwe, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hwx,
    inv_mul_le_iff₀ (by positivity), mul_one] at h
  have : ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ := by
    field_simp
  rw [this] at h
  linarith

theorem isClosed_truncatedCone (e₁ : E) (ε δ : ℝ) : IsClosed (truncatedCone e₁ ε δ) := by
  have hc : Continuous fun v : E ↦ ⟪e₁, v⟫ := continuous_const.inner continuous_id
  have e : truncatedCone e₁ ε δ = {v | -δ ≤ ⟪e₁, v⟫} ∩ ({v | ⟪e₁, v⟫ ≤ 1} ∩
      {v | ‖v - ⟪e₁, v⟫ • e₁‖ ≤ ε * (⟪e₁, v⟫ + δ)}) := rfl
  rw [e]
  refine (isClosed_le continuous_const hc).inter ((isClosed_le hc continuous_const).inter ?_)
  exact isClosed_le ((continuous_id.sub (hc.smul continuous_const)).norm)
    (continuous_const.mul (hc.add continuous_const))

theorem isClosed_polarSet (C : Set E) : IsClosed (polarSet C) := by
  have : polarSet C = ⋂ v ∈ C, {x | ⟪x, v⟫ ≤ 1} := by
    ext x
    simp [polarSet]
  rw [this]
  exact isClosed_biInter fun v _ ↦ isClosed_le (continuous_id.inner continuous_const)
    continuous_const

theorem convex_polarSet (C : Set E) : Convex ℝ (polarSet C) := by
  intro x hx y hy a b ha hb hab v hv
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hx v hv) ha
  have h2 := mul_le_mul_of_nonneg_left (hy v hv) hb
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem volume_truncatedCone {e₁ : E} (he : ‖e₁‖ = 1) {ε δ : ℝ} (hδ : 0 ≤ δ) :
    volume (truncatedCone e₁ ε δ) =
      ENNReal.ofReal ((1 + δ) ^ Module.finrank ℝ E) * volume (truncatedCone e₁ ε 0) := by
  rw [truncatedCone_eq_image he hδ, Measure.addHaar_image_homothety, abs_of_pos (by positivity)]

end B0121
