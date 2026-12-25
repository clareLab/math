module

public import B0121.Increment.PlaneArea
public import B0121.Increment.Support

@[expose] public section

namespace B0121

open MeasureTheory Real Set
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def parallelogram (x y : E) (t : ℝ) : Set E :=
  ((LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight y) ''
    (Icc (-1) 1 ×ˢ Icc (-(1 - t)) t)

theorem mem_parallelogram {x y : E} {t : ℝ} {k : E} :
    k ∈ parallelogram x y t ↔ ∃ α ∈ Icc (-1 : ℝ) 1, ∃ β ∈ Icc (-(1 - t)) t, α • x + β • y = k := by
  simp only [parallelogram, mem_image, mem_prod, Prod.exists, LinearMap.add_apply,
    LinearMap.smulRight_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  constructor
  · rintro ⟨α, β, ⟨hα, hβ⟩, h⟩
    exact ⟨α, hα, β, hβ, h⟩
  · rintro ⟨α, hα, β, hβ, h⟩
    exact ⟨α, β, ⟨hα, hβ⟩, h⟩

theorem convex_parallelogram (x y : E) (t : ℝ) : Convex ℝ (parallelogram x y t) :=
  ((convex_Icc _ _).prod (convex_Icc _ _)).linear_image _

theorem isCompact_parallelogram (x y : E) (t : ℝ) : IsCompact (parallelogram x y t) :=
  (isCompact_Icc.prod isCompact_Icc).image (LinearMap.continuous_of_finiteDimensional _)

theorem norm_le_of_mem_parallelogram {x y : E} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {k : E}
    (hk : k ∈ parallelogram x y t) : ‖k‖ ≤ ‖x‖ + ‖y‖ := by
  obtain ⟨α, hα, β, hβ, rfl⟩ := mem_parallelogram.1 hk
  have hα' : |α| ≤ 1 := abs_le.2 hα
  have hβ' : |β| ≤ 1 := abs_le.2 ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  calc ‖α • x + β • y‖ ≤ ‖α • x‖ + ‖β • y‖ := norm_add_le _ _
    _ = |α| * ‖x‖ + |β| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖x‖ + 1 * ‖y‖ := by gcongr
    _ = ‖x‖ + ‖y‖ := by ring

theorem smul_add_smul_mem_parallelogram {x y : E} {t α β : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1)
    (hβ : β ∈ Icc (-(1 - t)) t) : α • x + β • y ∈ parallelogram x y t :=
  mem_parallelogram.2 ⟨α, hα, β, hβ, rfl⟩

theorem parallelogram_nonempty (x y : E) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (parallelogram x y t).Nonempty :=
  ⟨_, smul_add_smul_mem_parallelogram (x := x) (y := y) (t := t) (α := 0) (β := 0)
    ⟨by norm_num, by norm_num⟩ ⟨by linarith, h0.le⟩⟩

theorem supportFunction_parallelogram {x y : E} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (g : E) :
    supportFunction (parallelogram x y t) g =
      |⟪x, g⟫| + max (t * ⟪y, g⟫) (-(1 - t) * ⟪y, g⟫) := by
  have hR : ∀ k ∈ parallelogram x y t, ‖k‖ ≤ ‖x‖ + ‖y‖ :=
    fun k hk ↦ norm_le_of_mem_parallelogram h0 h1 hk
  apply le_antisymm
  · refine supportFunction_le (parallelogram_nonempty x y h0 h1) fun k hk ↦ ?_
    obtain ⟨α, hα, β, hβ, rfl⟩ := mem_parallelogram.1 hk
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h3 : α * ⟪x, g⟫ ≤ |⟪x, g⟫| := by
      rcases le_total 0 ⟪x, g⟫ with h | h
      · rw [abs_of_nonneg h]
        nlinarith [hα.2]
      · rw [abs_of_nonpos h]
        nlinarith [hα.1]
    have h4 : β * ⟪y, g⟫ ≤ max (t * ⟪y, g⟫) (-(1 - t) * ⟪y, g⟫) := by
      rcases le_total 0 ⟪y, g⟫ with h | h
      · exact le_max_of_le_left (by nlinarith [hβ.2])
      · exact le_max_of_le_right (by nlinarith [hβ.1])
    linarith
  · obtain ⟨α, hα, hαe⟩ : ∃ α ∈ Icc (-1 : ℝ) 1, α * ⟪x, g⟫ = |⟪x, g⟫| := by
      rcases le_total 0 ⟪x, g⟫ with h | h
      · exact ⟨1, ⟨by norm_num, le_rfl⟩, by rw [abs_of_nonneg h, one_mul]⟩
      · exact ⟨-1, ⟨le_rfl, by norm_num⟩, by rw [abs_of_nonpos h]; ring⟩
    obtain ⟨β, hβ, hβe⟩ : ∃ β ∈ Icc (-(1 - t)) t,
        β * ⟪y, g⟫ = max (t * ⟪y, g⟫) (-(1 - t) * ⟪y, g⟫) := by
      rcases le_total 0 ⟪y, g⟫ with h | h
      · exact ⟨t, ⟨by linarith, le_rfl⟩, (max_eq_left (by nlinarith)).symm⟩
      · exact ⟨-(1 - t), ⟨le_rfl, by linarith⟩, (max_eq_right (by nlinarith)).symm⟩
    have h := inner_le_supportFunction hR (smul_add_smul_mem_parallelogram hα hβ) g
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hαe, hβe] at h
    exact h

theorem span_parallelogram {x y : E} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Submodule.span ℝ (parallelogram x y t) = Submodule.span ℝ {x, y} := by
  apply le_antisymm
  · refine Submodule.span_le.2 fun k hk ↦ ?_
    obtain ⟨α, -, β, -, rfl⟩ := mem_parallelogram.1 hk
    exact Submodule.mem_span_pair.2 ⟨α, β, rfl⟩
  · refine Submodule.span_le.2 fun z hz ↦ ?_
    rcases hz with hz | hz
    · rw [hz]
      have hm := smul_add_smul_mem_parallelogram (x := x) (y := y) (t := t) (α := 1) (β := 0)
        ⟨by norm_num, le_rfl⟩ ⟨by linarith, h0.le⟩
      rw [one_smul, zero_smul, add_zero] at hm
      exact Submodule.subset_span hm
    · rw [mem_singleton_iff.1 hz]
      have hm := smul_add_smul_mem_parallelogram (x := x) (y := y) (t := t) (α := 0) (β := t)
        ⟨by norm_num, by norm_num⟩ ⟨by linarith, le_rfl⟩
      rw [zero_smul, zero_add] at hm
      have h2 := Submodule.smul_mem _ t⁻¹ (Submodule.subset_span (R := ℝ) hm)
      rwa [smul_smul, inv_mul_cancel₀ h0.ne', one_smul] at h2

theorem finrank_span_pair {x y : E} (hΛ : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set E)) = 2 := by
  have hli : LinearIndependent ℝ ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s u hsu
    have e1 : s * ‖x‖ ^ 2 + u * ⟪x, y⟫ = 0 := by
      have h := congrArg (fun w ↦ ⟪x, w⟫) hsu
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq] at h
      linarith
    have e2 : s * ⟪x, y⟫ + u * ‖y‖ ^ 2 = 0 := by
      have h := congrArg (fun w ↦ ⟪y, w⟫) hsu
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq] at h
      rw [real_inner_comm x y] at h
      linarith
    have hs : s * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) = 0 := by
      linear_combination ‖y‖ ^ 2 * e1 - ⟪x, y⟫ * e2
    have hu : u * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) = 0 := by
      linear_combination ‖x‖ ^ 2 * e2 - ⟪x, y⟫ * e1
    exact ⟨(mul_eq_zero.1 hs).resolve_right hΛ.ne', (mul_eq_zero.1 hu).resolve_right hΛ.ne'⟩
  have hr : Set.range ![x, y] = {x, y} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (h | h)
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [mem_singleton_iff.1 h]⟩
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]

theorem exists_ball_subset_parallelogram {x y : E} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hΛ : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) :
    ∃ r > 0, ∀ v ∈ Submodule.span ℝ (parallelogram x y t), ‖v‖ < r →
      v ∈ parallelogram x y t := by
  have hm : 0 < min t (1 - t) := lt_min h0 (by linarith)
  have hmt : min t (1 - t) ≤ t := min_le_left _ _
  have hm1 : min t (1 - t) ≤ 1 - t := min_le_right _ _
  have hN : 0 < 2 * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖) + 1 := by positivity
  refine ⟨min t (1 - t) * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) /
    (2 * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖) + 1), div_pos (mul_pos hm hΛ) hN, fun v hv hvr ↦ ?_⟩
  rw [span_parallelogram h0 h1] at hv
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 hv
  have hvN : ‖v‖ * (2 * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖) + 1) <
      min t (1 - t) * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) := by
    rwa [lt_div_iff₀ hN] at hvr
  have hvx : ⟪v, x⟫ = α * ‖x‖ ^ 2 + β * ⟪x, y⟫ := by
    rw [← hαβ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm x y]
  have hvy : ⟪v, y⟫ = α * ⟪x, y⟫ + β * ‖y‖ ^ 2 := by
    rw [← hαβ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hαD : α * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) = ‖y‖ ^ 2 * ⟪v, x⟫ - ⟪x, y⟫ * ⟪v, y⟫ := by
    rw [hvx, hvy]
    ring
  have hβD : β * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) = ‖x‖ ^ 2 * ⟪v, y⟫ - ⟪x, y⟫ * ⟪v, x⟫ := by
    rw [hvx, hvy]
    ring
  have h1x := abs_real_inner_le_norm v x
  have h1y := abs_real_inner_le_norm v y
  have hxy := abs_real_inner_le_norm x y
  have hnx := norm_nonneg x
  have hny := norm_nonneg y
  have hnv := norm_nonneg v
  have hsub : ∀ p q : ℝ, |p - q| ≤ |p| + |q| := fun p q ↦ by
    have := le_abs_self p
    have := neg_abs_le p
    have := le_abs_self q
    have := neg_abs_le q
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hp1 : 0 ≤ ‖v‖ * ‖x‖ ^ 2 * ‖y‖ := by positivity
  have hp2 : 0 ≤ ‖v‖ * ‖x‖ * ‖y‖ ^ 2 := by positivity
  have hα : |α| * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) ≤
      ‖v‖ * (2 * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖) + 1) := by
    rw [← abs_of_pos hΛ, ← abs_mul, hαD]
    calc |‖y‖ ^ 2 * ⟪v, x⟫ - ⟪x, y⟫ * ⟪v, y⟫|
        ≤ |‖y‖ ^ 2 * ⟪v, x⟫| + |⟪x, y⟫ * ⟪v, y⟫| := hsub _ _
      _ = ‖y‖ ^ 2 * |⟪v, x⟫| + |⟪x, y⟫| * |⟪v, y⟫| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ‖y‖ ^ 2 * (‖v‖ * ‖x‖) + (‖x‖ * ‖y‖) * (‖v‖ * ‖y‖) := by gcongr
      _ ≤ ‖v‖ * (2 * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖) + 1) := by nlinarith
  have hβ : |β| * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) ≤
      ‖v‖ * (2 * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖) + 1) := by
    rw [← abs_of_pos hΛ, ← abs_mul, hβD]
    calc |‖x‖ ^ 2 * ⟪v, y⟫ - ⟪x, y⟫ * ⟪v, x⟫|
        ≤ |‖x‖ ^ 2 * ⟪v, y⟫| + |⟪x, y⟫ * ⟪v, x⟫| := hsub _ _
      _ = ‖x‖ ^ 2 * |⟪v, y⟫| + |⟪x, y⟫| * |⟪v, x⟫| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ‖x‖ ^ 2 * (‖v‖ * ‖y‖) + (‖x‖ * ‖y‖) * (‖v‖ * ‖x‖) := by gcongr
      _ ≤ ‖v‖ * (2 * ‖x‖ * ‖y‖ * (‖x‖ + ‖y‖) + 1) := by nlinarith
  have hαm : |α| < min t (1 - t) := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_right hc hΛ.le
    linarith
  have hβm : |β| < min t (1 - t) := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_right hc hΛ.le
    linarith
  rw [abs_lt] at hαm hβm
  rw [← hαβ]
  exact smul_add_smul_mem_parallelogram ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

theorem finrank_span_parallelogram {x y : E} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hΛ : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) :
    Module.finrank ℝ (Submodule.span ℝ (parallelogram x y t)) = 2 := by
  rw [span_parallelogram h0 h1]
  exact finrank_span_pair hΛ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem polarVolume_parallelogram {x y : E} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hΛ : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) :
    polarVolume (parallelogram x y t) =
      1 / (√(‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) * t * (1 - t)) := by
  have hR : ∀ k ∈ parallelogram x y t, ‖k‖ ≤ ‖x‖ + ‖y‖ :=
    fun k hk ↦ norm_le_of_mem_parallelogram h0 h1 hk
  have hK := parallelogram_nonempty x y h0 h1
  have h2 := finrank_span_parallelogram h0 h1 hΛ
  have hx : x ∈ Submodule.span ℝ (parallelogram x y t) := by
    rw [span_parallelogram h0 h1]
    exact Submodule.subset_span (mem_insert x {y})
  have hy : y ∈ Submodule.span ℝ (parallelogram x y t) := by
    rw [span_parallelogram h0 h1]
    exact Submodule.subset_span (mem_insert_of_mem x (mem_singleton y))
  set X : Submodule.span ℝ (parallelogram x y t) := ⟨x, hx⟩
  set Y : Submodule.span ℝ (parallelogram x y t) := ⟨y, hy⟩
  have hXY : ‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := rfl
  have hset : {v : Submodule.span ℝ (parallelogram x y t) |
      ∀ k ∈ parallelogram x y t, ⟪k, (v : E)⟫ ≤ 1} =
      {v | (⟪X, v⟫, ⟪Y, v⟫) ∈ {q : ℝ × ℝ | |q.1| + max (t * q.2) (-(1 - t) * q.2) ≤ 1}} := by
    ext v
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      have h' := supportFunction_le hK h
      rw [supportFunction_parallelogram h0 h1] at h'
      exact h'
    · intro h k hk
      have h' : supportFunction (parallelogram x y t) v ≤ 1 := by
        rw [supportFunction_parallelogram h0 h1]
        exact h
      exact (inner_le_supportFunction hR hk _).trans h'
  have hs : 0 < √(‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) := Real.sqrt_pos.2 hΛ
  have h1t : 0 < 1 - t := by linarith
  have hc : 0 ≤ 1 / t + 1 / (1 - t) :=
    add_nonneg (one_div_nonneg.2 h0.le) (one_div_nonneg.2 h1t.le)
  have hs' := hs.ne'
  have h0' := h0.ne'
  have h1t' := h1t.ne'
  rw [polarVolume, hset, volume_setOf_inner_pair_mem h2 X Y hΛ (measurableSet_kite t),
    hXY, volume_kite h0 h1, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hs.le) hc)]
  field_simp
  ring

end B0121
