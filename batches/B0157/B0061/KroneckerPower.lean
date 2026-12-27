module

public import B0061.RankFunction.Kronecker
public import B0061.RankFunction.Variance

@[expose] public section

namespace B0061

open Finset Matrix Filter Topology B0034.Statements
open scoped Kronecker

section Rounding

theorem abs_integral_sub_min_le {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc 0 1))
    (hanti : AntitoneOn b (Set.Icc 0 1)) (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b u)
    (h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, b u ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |(∫ u in (0 : ℝ)..s, b u) - min s (∫ u in (0 : ℝ)..1, b u)| ≤
      4 * ∫ u in (0 : ℝ)..1, b u * (1 - b u) := by
  have hII : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc 0 1) → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∀ y ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable φ MeasureTheory.volume x y :=
    fun hφ x hx y hy => (hφ.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have hc1 : ContinuousOn (fun u => 1 - b u) (Set.Icc 0 1) := continuousOn_const.sub hb
  have hcb : ContinuousOn (fun u => b u * (1 - b u)) (Set.Icc 0 1) := hb.mul hc1
  have hcc : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) := continuousOn_const
  have hc2 : ContinuousOn (fun u => 2 * (b u * (1 - b u))) (Set.Icc 0 1) :=
    continuousOn_const.mul hcb
  have hI0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  obtain ⟨θ, hθ0, hθ1, hθa, hθb⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (∀ u ∈ Set.Ioo 0 θ, 1 / 2 ≤ b u) ∧ ∀ u ∈ Set.Ioo θ 1, b u ≤ 1 / 2 := by
    by_cases hb0 : b 0 ≤ 1 / 2
    · refine ⟨0, le_refl 0, zero_le_one, fun u hu => absurd hu.2 (not_lt.mpr hu.1.le),
        fun u hu => ?_⟩
      exact (hanti hI0 ⟨hu.1.le, hu.2.le⟩ hu.1.le).trans hb0
    by_cases hb1 : 1 / 2 ≤ b 1
    · refine ⟨1, zero_le_one, le_refl 1, fun u hu => ?_,
        fun u hu => absurd hu.2 (not_lt.mpr hu.1.le)⟩
      exact hb1.trans (hanti ⟨hu.1.le, hu.2.le⟩ hI1 hu.2.le)
    push Not at hb0 hb1
    obtain ⟨θ, hθ, hbθ⟩ := intermediate_value_Icc' zero_le_one hb ⟨hb1.le, hb0.le⟩
    refine ⟨θ, hθ.1, hθ.2, fun u hu => ?_, fun u hu => ?_⟩
    · rw [← hbθ]
      exact hanti ⟨hu.1.le, hu.2.le.trans hθ.2⟩ hθ hu.2.le
    · rw [← hbθ]
      exact hanti hθ ⟨hθ.1.trans hu.1.le, hu.2.le⟩ hu.1.le
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ0, hθ1⟩
  have hbbn : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y →
      0 ≤ ∫ u in x..y, b u * (1 - b u) := fun x hx y hy hxy =>
    intervalIntegral.integral_nonneg hxy fun u hu =>
      mul_nonneg (h0 u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩)
        (sub_nonneg.mpr (h1 u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩))
  have hΛ := hbbn 0 hI0 1 hI1 zero_le_one
  have hbb : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ u in (0 : ℝ)..x, b u * (1 - b u) ≤
      ∫ u in (0 : ℝ)..1, b u * (1 - b u) := fun x hx => by
    have e := intervalIntegral.integral_add_adjacent_intervals (hII hcb 0 hI0 x hx)
      (hII hcb x hx 1 hI1)
    have n := hbbn x hx 1 hI1 hx.2
    linarith
  have hone : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∫ u in x..y, (1 - b u) = (y - x) - ∫ u in x..y, b u := fun x hx y hy => by
    rw [intervalIntegral.integral_sub (hII hcc x hx y hy) (hII hb x hx y hy),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hkey : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(∫ u in (0 : ℝ)..x, b u) - min x θ| ≤
      2 * ∫ u in (0 : ℝ)..1, b u * (1 - b u) := by
    intro x hx
    rcases le_total x θ with hxθ | hxθ
    · rw [min_eq_left hxθ]
      have hA := intervalIntegral.integral_mono_on_of_le_Ioo hx.1 (hII hc1 0 hI0 x hx)
        (hII hc2 0 hI0 x hx) fun u hu => by
          have hbu := hθa u ⟨hu.1, hu.2.trans_le hxθ⟩
          have hb1 := h1 u ⟨hu.1.le, hu.2.le.trans hx.2⟩
          nlinarith
      have hB := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hx.1 fun u hu =>
        sub_nonneg.mpr (h1 u ⟨hu.1, hu.2.trans hx.2⟩)
      rw [intervalIntegral.integral_const_mul] at hA
      have hC := hone 0 hI0 x hx
      have hD := hbb x hx
      rw [abs_le]
      constructor <;> linarith
    · rw [min_eq_right hxθ]
      have e1 := intervalIntegral.integral_add_adjacent_intervals (hII hb 0 hI0 θ hθ)
        (hII hb θ hθ x hx)
      have e2 := intervalIntegral.integral_add_adjacent_intervals (hII hcb 0 hI0 θ hθ)
        (hII hcb θ hθ x hx)
      have hA := intervalIntegral.integral_mono_on_of_le_Ioo hθ0 (hII hc1 0 hI0 θ hθ)
        (hII hc2 0 hI0 θ hθ) fun u hu => by
          have hbu := hθa u hu
          have hb1 := h1 u ⟨hu.1.le, hu.2.le.trans hθ1⟩
          nlinarith
      have hB := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hθ0 fun u hu =>
        sub_nonneg.mpr (h1 u ⟨hu.1, hu.2.trans hθ1⟩)
      have hA' := intervalIntegral.integral_mono_on_of_le_Ioo hxθ (hII hb θ hθ x hx)
        (hII hc2 θ hθ x hx) fun u hu => by
          have hbu := hθb u ⟨hu.1, hu.2.trans_le hx.2⟩
          have hb0 := h0 u ⟨hθ0.trans hu.1.le, hu.2.le.trans hx.2⟩
          nlinarith
      have hB' := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hxθ fun u hu =>
        h0 u ⟨hθ0.trans hu.1, hu.2.trans hx.2⟩
      rw [intervalIntegral.integral_const_mul] at hA hA'
      have hC := hone 0 hI0 θ hθ
      have hD := hbb x hx
      have hE := hbbn 0 hI0 θ hθ hθ0
      have hE' := hbbn θ hθ x hx hxθ
      rw [abs_le]
      constructor <;> linarith
  have hk1 := hkey 1 hI1
  rw [min_eq_right hθ1] at hk1
  have hk := abs_le.mp (hkey s ⟨hs0, hs1⟩)
  have hm := abs_min_sub_min_le_max s θ s (∫ u in (0 : ℝ)..1, b u)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_sub_comm θ] at hm
  have hm' := abs_le.mp (hm.trans hk1)
  rw [abs_le]
  constructor <;> linarith [hk.1, hk.2, hm'.1, hm'.2]

end Rounding

section Words

variable {K : Type*} [Field K] {d : ℕ}

theorem wordKron_succ (A : Matrix (Fin d) (Fin d) K) (k : ℕ) :
    (wordKron A (k + 1)).submatrix (consE d k) (consE d k) = A ⊗ₖ wordKron A k := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [wordKron, consE, Fin.prod_univ_succ]

theorem wordKron_add (A : Matrix (Fin d) (Fin d) K) (k : ℕ) :
    (wordKron A (k + k)).submatrix (appE d k) (appE d k) = wordKron A k ⊗ₖ wordKron A k := by
  ext ⟨x, x'⟩ ⟨y, y'⟩
  simp [wordKron, appE, Fin.prod_univ_add, finSumFinEquiv_symm_apply_natAdd, -Fin.natAdd_eq_addNat]

theorem wordKron_isUnit {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (k : ℕ) :
    IsUnit (wordKron A k) := by
  induction k with
  | zero =>
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    simp [wordKron]
  | succ k ih =>
    have h := Matrix.IsUnit.kronecker hA ih
    rw [← wordKron_succ, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self] at h
    rwa [Matrix.isUnit_iff_isUnit_det]

theorem kronNormRank_succ_eq (A : Matrix (Fin d) (Fin d) K) (k : ℕ) (s t : ℝ) :
    kronNormRank A (k + 1) s t = normExpRank (A ⊗ₖ wordKron A k) s t := by
  rw [kronNormRank, ← wordKron_succ, normExpRank_submatrix]

theorem kronNormRank_add_eq (A : Matrix (Fin d) (Fin d) K) (k : ℕ) (s t : ℝ) :
    kronNormRank A (k + k) s t = normExpRank (wordKron A k ⊗ₖ wordKron A k) s t := by
  rw [kronNormRank, ← wordKron_add, normExpRank_submatrix]

theorem continuous_kronNormRank (A : Matrix (Fin d) (Fin d) K) (k : ℕ) (t : ℝ) :
    Continuous fun s => kronNormRank A k s t :=
  continuous_normExpRank (wordKron A k) t

theorem kronNormRank_succ_ge {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (hd : 0 < d) (k : ℕ)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    kronNormRank A k s t ≤ kronNormRank A (k + 1) s t := by
  rw [kronNormRank_succ_eq]
  exact normExpRank_kron_ge hA hd (wordKron A k) hs0 hs1 ht0 ht1

theorem integratedRank_mono {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (hd : 0 < d) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Monotone (integratedRank A t) :=
  monotone_nat_of_le_succ fun k => by
    show ∫ s in (0 : ℝ)..1, kronNormRank A k s t ≤ ∫ s in (0 : ℝ)..1, kronNormRank A (k + 1) s t
    exact intervalIntegral.integral_mono_on zero_le_one
      ((continuous_kronNormRank A k t).intervalIntegrable 0 1)
      ((continuous_kronNormRank A (k + 1) t).intervalIntegrable 0 1)
      fun s hs => kronNormRank_succ_ge hA hd k hs.1 hs.2 ht0 ht1

theorem integratedRank_le_one (A : Matrix (Fin d) (Fin d) K) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (k : ℕ) :
    integratedRank A t k ≤ 1 := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((continuous_kronNormRank A k t).intervalIntegrable 0 1)
    ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).intervalIntegrable 0 1)
    fun s hs => (normExpRank_le_min (wordKron A k) hs.1 hs.2 ht0 ht1).trans (min_le_right _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
  exact h

theorem tendsto_integratedRank {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (hd : 0 < d) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Tendsto (integratedRank A t) atTop
        (𝓝 (⨆ k, integratedRank A t k)) :=
  tendsto_atTop_ciSup (integratedRank_mono hA hd ht0 ht1) ⟨1, by
    rintro _ ⟨k, rfl⟩
    exact integratedRank_le_one A ht0 ht1 k⟩

theorem tendsto_integratedRank_succ_sub {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (hd : 0 < d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun k => integratedRank A t (k + 1) - integratedRank A t k) atTop (𝓝 0) := by
  have h := tendsto_integratedRank hA hd ht0 ht1
  have h2 := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at h2
  exact h2

theorem tendsto_integratedRank_add_sub {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (hd : 0 < d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun k => integratedRank A t (k + k) - integratedRank A t k) atTop (𝓝 0) := by
  have h := tendsto_integratedRank hA hd ht0 ht1
  have hkk : Tendsto (fun k : ℕ => k + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k k) tendsto_id
  have h2 := (h.comp hkk).sub h
  rw [sub_self] at h2
  exact h2

theorem bernVarIntegral_eq (A : Matrix (Fin d) (Fin d) K) (t : ℝ) (k : ℕ) :
    bernVarIntegral A t k = (∫ u in (0 : ℝ)..1, bernGainVar (wordKron A k) u t) +
      ∫ u in (0 : ℝ)..1, gainVar (wordKron A k) u t := by
  unfold bernVarIntegral
  simp only [meanGain_mul_one_sub]
  exact intervalIntegral.integral_add ((continuous_bernGainVar _ t).intervalIntegrable 0 1)
    ((continuous_gainVar _ t).intervalIntegrable 0 1)

theorem bernVarIntegral_nonneg (A : Matrix (Fin d) (Fin d) K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (k : ℕ) : 0 ≤ bernVarIntegral A t k := by
  unfold bernVarIntegral
  exact intervalIntegral.integral_nonneg zero_le_one fun s hs => by
    have h := meanGain_mem_Icc (wordKron A k) hs.1 hs.2 ht0 ht1
    exact mul_nonneg h.1 (sub_nonneg.mpr h.2)

theorem bernVarIntegral_le {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) {η δ η₂ δ₂ : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hδ : 0 < δ) (hδη : δ ≤ η / 2) (hη₂ : 0 < η₂) (hη₂1 : η₂ < 1) (hδ₂ : 0 < δ₂)
    (hδη₂ : δ₂ ≤ 1 - η₂) :
    bernVarIntegral A t k ≤ η / 2 + d * 2 ^ (d - 1) / η ^ d *
        ((integratedRank A t (k + 1) - integratedRank A t k) / δ + δ) +
      (2 * η₂ + 2 * δ₂ + 2 / (δ₂ * η₂) * (integratedRank A t (k + k) - integratedRank A t k)) := by
  have hW := wordKron_isUnit hA k
  have h1 := integral_bernGainVar_le hA hA' (wordKron A k) ht0 ht1 hη hη2 hδ hδη
  have h2 := integral_gainVar_le hW ht0 ht1 hη₂ hη₂1 hδ₂ hδη₂
  have e1 : ∫ s in (0 : ℝ)..1, normExpRank (A ⊗ₖ wordKron A k) s t - normExpRank
      (wordKron A k) s t =
      integratedRank A t (k + 1) - integratedRank A t k := by
    simp only [← kronNormRank_succ_eq]
    exact intervalIntegral.integral_sub
        ((continuous_kronNormRank A (k + 1) t).intervalIntegrable 0 1)
      ((continuous_kronNormRank A k t).intervalIntegrable 0 1)
  have e2 : ∫ s in (0 : ℝ)..1, normExpRank (wordKron A k ⊗ₖ wordKron A k) s t - normExpRank
      (wordKron A k) s t =
      integratedRank A t (k + k) - integratedRank A t k := by
    simp only [← kronNormRank_add_eq]
    exact intervalIntegral.integral_sub
        ((continuous_kronNormRank A (k + k) t).intervalIntegrable 0 1)
      ((continuous_kronNormRank A k t).intervalIntegrable 0 1)
  rw [e1] at h1
  rw [e2] at h2
  rw [bernVarIntegral_eq]
  linarith

theorem tendsto_bernVarIntegral {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Tendsto (bernVarIntegral A t) atTop (𝓝 0) := by
  have hd := pos_of_not_isMonomial hA'
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 := tendsto_integratedRank_succ_sub hA hd ht0 ht1
  have h2 := tendsto_integratedRank_add_sub hA hd ht0 ht1
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k =>
    ha.trans_le (bernVarIntegral_nonneg A ht0 ht1 k), fun a ha => ?_⟩
  obtain ⟨η, hη0, hη2, hηa⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ a / 8 :=
    ⟨min (a / 8) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
      min_le_left _ _⟩
  have hC : 0 < (d : ℝ) * 2 ^ (d - 1) / η ^ d :=
    div_pos (mul_pos hdR (pow_pos two_pos _)) (pow_pos hη0 _)
  obtain ⟨δ, hδ0, hδη, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ η / 2 ∧
      (d : ℝ) * 2 ^ (d - 1) / η ^ d * δ ≤ a / 8 :=
    ⟨min (η / 2) (a / 8 / ((d : ℝ) * 2 ^ (d - 1) / η ^ d)),
      lt_min (by linarith) (div_pos (by linarith) hC), min_le_left _ _,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq
        (mul_div_cancel₀ _ hC.ne')⟩
  obtain ⟨η₂, hη₂0, hη₂1, hη₂a⟩ : ∃ η₂ : ℝ, 0 < η₂ ∧ η₂ ≤ 1 / 2 ∧ η₂ ≤ a / 16 :=
    ⟨min (a / 16) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
      min_le_left _ _⟩
  have hu : Tendsto (fun k => η / 2 + d * 2 ^ (d - 1) / η ^ d *
        ((integratedRank A t (k + 1) - integratedRank A t k) / δ + δ) +
      (2 * η₂ + 2 * (η₂ / 2) + 2 / (η₂ / 2 * η₂) *
          (integratedRank A t (k + k) - integratedRank A t k))) atTop
      (𝓝 (η / 2 + d * 2 ^ (d - 1) / η ^ d * (0 / δ + δ) +
        (2 * η₂ + 2 * (η₂ / 2) + 2 / (η₂ / 2 * η₂) * 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul ((h1.div_const δ).add tendsto_const_nhds))).add
      (tendsto_const_nhds.add (tendsto_const_nhds.mul h2))
  have hL : η / 2 + d * 2 ^ (d - 1) / η ^ d * (0 / δ + δ) +
      (2 * η₂ + 2 * (η₂ / 2) + 2 / (η₂ / 2 * η₂) * 0) < a := by
    rw [zero_div, zero_add, mul_zero, add_zero]
    linarith
  filter_upwards [hu.eventually (gt_mem_nhds hL)] with k hk
  exact (bernVarIntegral_le hA hA' ht0 ht1 k hη0 hη2 hδ0 hδη hη₂0 (by linarith) (by linarith)
    (by linarith)).trans_lt hk

theorem abs_kronNormRank_sub_min_le {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hd : 0 < d) (k : ℕ)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |kronNormRank A k s t - min (s + t) 1| ≤ 4 * bernVarIntegral A t k := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hW := wordKron_isUnit hA k
  have hR := normExpRank_eq_add_integral_meanGain hW s t
  have hR1 := normExpRank_eq_add_integral_meanGain hW 1 t
  rw [normExpRank_one_left] at hR1
  have h := abs_integral_sub_min_le (b := fun u => meanGain (wordKron A k) u t)
    (continuous_meanGain _ t).continuousOn (meanGain_antitoneOn _ ht0 ht1)
    (fun u hu => (meanGain_mem_Icc _ hu.1 hu.2 ht0 ht1).1)
    (fun u hu => (meanGain_mem_Icc _ hu.1 hu.2 ht0 ht1).2) hs0 hs1
  have hc : ∫ u in (0 : ℝ)..1, meanGain (wordKron A k) u t = 1 - t := by linarith
  rw [hc] at h
  have hmin : min (s + t) 1 = t + min s (1 - t) := by
    rcases le_total s (1 - t) with h' | h'
    · rw [min_eq_left h', min_eq_left (show s + t ≤ 1 by linarith)]
      ring
    · rw [min_eq_right h', min_eq_right (show 1 ≤ s + t by linarith)]
      ring
  unfold kronNormRank
  rw [hR, hmin]
  have e : t + (∫ u in (0 : ℝ)..s, meanGain (wordKron A k) u t) - (t + min s (1 - t)) =
      (∫ u in (0 : ℝ)..s, meanGain (wordKron A k) u t) - min s (1 - t) := by ring
  rw [e]
  exact h

theorem kronNormRank_uniform {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (hA' : ¬ IsMonomial A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      |kronNormRank A k s t - min (s + t) 1| ≤ ε := by
  have hd := pos_of_not_isMonomial hA'
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm0 : (0 : ℝ) < m := (div_pos two_pos hε).trans hm
  have hmε : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  have hgrid : ∀ j : Fin (m + 1), ((j : ℕ) : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨div_nonneg (Nat.cast_nonneg _) hm0.le,
      (div_le_one₀ hm0).mpr (by exact_mod_cast Nat.lt_succ_iff.mp j.2)⟩
  have hev : ∀ᶠ k in atTop, ∀ j : Fin (m + 1), 4 * bernVarIntegral A
      (((j : ℕ) : ℝ) / m) k ≤ ε / 2 := by
    rw [Filter.eventually_all]
    intro j
    filter_upwards [(tendsto_bernVarIntegral hA hA' (hgrid j).1 (hgrid j).2).eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / 8 by linarith))] with k hk
    linarith
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨k₀, fun k hk s t hs0 hs1 ht0 ht1 => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), (j : ℕ) = ⌊t * m⌋₊ :=
    ⟨⟨⌊t * m⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by nlinarith))⟩, rfl⟩
  have hj1 : ((j : ℕ) : ℝ) ≤ t * m := by
    rw [hj]
    exact Nat.floor_le (mul_nonneg ht0 hm0.le)
  have hj2 : t * m < ((j : ℕ) : ℝ) + 1 := by
    rw [hj]
    exact Nat.lt_floor_add_one _
  have htj : ((j : ℕ) : ℝ) / m ≤ t := (div_le_iff₀ hm0).mpr hj1
  have htj2 : t - ((j : ℕ) : ℝ) / m < ε / 2 := by
    have e : (t - ((j : ℕ) : ℝ) / m) * m = t * m - (j : ℕ) := by
      rw [sub_mul, div_mul_cancel₀ _ hm0.ne']
    nlinarith
  have hR1 := normExpRank_le_min (wordKron A k) hs0 hs1 ht0 ht1
  have hR2 := normExpRank_monotoneOn_right (wordKron A k) hs0 hs1 (hgrid j) ⟨ht0, ht1⟩ htj
  have hR3 := abs_le.mp ((abs_kronNormRank_sub_min_le hA hd k hs0 hs1 (hgrid j).1 (hgrid j).2).trans
    (hk₀ k hk j))
  have hmin : min (s + t) 1 ≤ min (s + ((j : ℕ) : ℝ) / m) 1 + (t - ((j : ℕ) : ℝ) / m) := by
    rcases le_total (s + ((j : ℕ) : ℝ) / m) 1 with h | h
    · rw [min_eq_left h]
      linarith [min_le_left (s + t) 1]
    · rw [min_eq_right h]
      linarith [min_le_right (s + t) 1]
  unfold kronNormRank at hR3 ⊢
  rw [abs_le]
  constructor <;> linarith

end Words

end B0061
