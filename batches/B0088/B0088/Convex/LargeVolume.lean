module

public import B0088.Convex.Discrepancy
public import B0088.Convex.Counting
public import B0088.Convex.BrunnMinkowski

@[expose] public section

namespace B0088

open MeasureTheory Finset
open scoped ENNReal Pointwise

theorem exp_neg_inv_le {c : ℝ} (hc : 0 < c) : Real.exp (-(1 / c)) ≤ c := by
  have h := Real.add_one_le_exp (1 / c)
  have h1 : 1 / c ≤ Real.exp (1 / c) := by linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hc, ← one_div]
  exact h1

theorem prod_min_ge {m : ℕ} (hm : 0 < m) {l : Fin m → ℝ} (hl : ∀ i, 0 < l i) :
    (63 / 64 : ℝ) ^ m ≤ ∏ i, min 1 (64 * (∑ j, l j) / (m * l i)) := by
  set L := ∑ j, l j with hL
  have hL0 : 0 < L := sum_pos (fun i _ => hl i) ⟨⟨0, hm⟩, mem_univ _⟩
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hterm : ∀ i, Real.exp (-(m * l i / (64 * L))) ≤ min 1 (64 * L / (m * l i)) := by
    intro i
    refine le_min (Real.exp_le_one_iff.mpr (by
      have := div_pos (mul_pos hm0 (hl i)) (mul_pos (by norm_num : (0 : ℝ) < 64) hL0)
      linarith)) ?_
    have hc : 0 < 64 * L / (m * l i) := div_pos (by positivity) (mul_pos hm0 (hl i))
    have h := exp_neg_inv_le hc
    rwa [one_div_div] at h
  calc (63 / 64 : ℝ) ^ m ≤ Real.exp (-(1 / 64)) ^ m := by
        refine pow_le_pow_left₀ (by norm_num) ?_ m
        have := Real.add_one_le_exp (-(1 / 64 : ℝ))
        linarith
    _ = ∏ i : Fin m, Real.exp (-(m * l i / (64 * L))) := by
        rw [← Real.exp_sum, ← Real.exp_nat_mul]
        congr 1
        rw [sum_neg_distrib, ← sum_div, ← mul_sum, ← hL]
        field_simp [hL0.ne']
    _ ≤ ∏ i, min 1 (64 * L / (m * l i)) :=
        prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => hterm i

theorem uniformMean_supportFunction_neg {m : ℕ} (K : Set (Fin m → ℝ)) (t : Fin m → ℝ) :
    uniformMean (fun σ => supportFunction K (-fun i => t i * rademacher (σ i))) =
      uniformMean (fun σ => supportFunction K (fun i => t i * rademacher (σ i))) := by
  have hinv : Function.Involutive fun σ : Fin m → Bool => fun i => !σ i :=
    fun σ => funext fun i => Bool.not_not _
  have e : ∀ σ : Fin m → Bool, (-fun i => t i * rademacher (σ i)) =
      fun i => t i * rademacher ((fun i => !σ i) i) := by
    intro σ
    ext i
    cases h : σ i <;> simp [h]
  simp only [uniformMean, e]
  congr 1
  exact Equiv.sum_comp (hinv.toPerm _)
    (fun σ => supportFunction K fun i => t i * rademacher (σ i))

theorem volume_inter_superlevel_le {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hfc : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) {t : Fin m → ℝ} {W P : ℝ} (hW : 0 < W)
    (hI : ∫ x in Set.Icc (-t) t, f x ≤ P * W) :
    volume (Set.Icc (-t) t ∩ {x | 4 * W ≤ f x}) ≤ ENNReal.ofReal (P / 4) := by
  have hint : Integrable f (volume.restrict (Set.Icc (-t) t)) := hfc.integrableOn_Icc
  have h := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Set.Icc (-t) t))
    (ae_of_all _ hf0) hint (4 * W)
  have hm : MeasurableSet {x | 4 * W ≤ f x} := measurableSet_le measurable_const hfc.measurable
  rw [measureReal_def, Measure.restrict_apply hm, Set.inter_comm] at h
  have hfin : volume (Set.Icc (-t) t ∩ {x | 4 * W ≤ f x}) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt
      (isCompact_Icc.measure_lt_top)).ne
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have := h.trans hI
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  nlinarith [ENNReal.toReal_nonneg (a := volume (Set.Icc (-t) t ∩ {x | 4 * W ≤ f x}))]

theorem exists_large_discrepancyBody_of_weights {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {m : ℕ} (hm : 0 < m) (s : Fin m → G) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hN : 1 < Fintype.card G) {l : Fin m → ℝ} (hl : ∀ i, 0 < l i) :
    ∃ b : Fin m → ℝ, (∀ i, 0 ≤ b i) ∧
      ENNReal.ofReal ((2 * (63 / 64 * (31 / 32) * (100 / 103))) ^ m / 2) ≤
        volume (discrepancyBody (energyCone s w) b) ∧
      ∑ i, l i * b i ≤
        2 ^ 16 * Real.exp 1 ^ 2 * √(Real.log (Fintype.card G) / m) * ∑ i, l i := by
  classical
  set C := energyCone s w
  have hC : IsNonnegCone C := isNonnegCone_energyCone s fun i => (hw i).le
  set L := ∑ i, l i with hL
  have hL0 : 0 < L := sum_pos (fun i _ => hl i) ⟨⟨0, hm⟩, mem_univ _⟩
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog : 0 < Real.log (Fintype.card G) := Real.log_pos (by exact_mod_cast hN)
  set u := √(Real.log (Fintype.card G) / m)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos hlog hm0)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  set W := 32 * Real.exp 1 ^ 2 * u * L with hWdef
  have hW0 : 0 < W := by positivity
  set t : Fin m → ℝ := fun i => min 1 (64 * L / (m * l i))
  have ht0 : ∀ i, 0 < t i := fun i =>
    lt_min one_pos (div_pos (by positivity) (mul_pos hm0 (hl i)))
  have ht1 : ∀ i, t i ≤ 1 := fun i => min_le_left _ _
  have htl : ∀ i, t i * l i ≤ 64 * L / m := by
    intro i
    have h := min_le_right 1 (64 * L / (m * l i))
    calc t i * l i ≤ 64 * L / (m * l i) * l i := mul_le_mul_of_nonneg_right h (hl i).le
      _ = 64 * L / m := by field_simp [(hl i).ne']
  set F := supportFunction (C ∩ Set.Iic l) with hFdef
  have hl0 : ∀ i, 0 ≤ l i := fun i => (hl i).le
  have hF0 : ∀ x, 0 ≤ F x := supportFunction_nonneg hC hl0
  have hFc : Continuous F := continuous_supportFunction hC hl0
  have hFconv : ConvexOn ℝ Set.univ F := convexOn_supportFunction hC hl0
  have hwid : uniformMean (fun σ => F (fun i => t i * rademacher (σ i))) ≤ W := by
    refine (width_le s hw hl fun i => (ht0 i).le).trans ?_
    have hsq : ∑ i, (t i * l i) ^ 2 ≤ 64 * L ^ 2 / m := by
      calc ∑ i, (t i * l i) ^ 2 ≤ ∑ i, 64 * L / m * l i := sum_le_sum fun i _ => by
            have h1 := htl i
            have h2 : t i * l i ≤ l i := by nlinarith [ht1 i, hl i]
            have h3 : 0 ≤ t i * l i := mul_nonneg (ht0 i).le (hl i).le
            nlinarith
        _ = 64 * L ^ 2 / m := by rw [← mul_sum, ← hL]; ring
    have h1 : √(Real.log (Fintype.card G) * ∑ i, (t i * l i) ^ 2) ≤ 8 * L * u := by
      calc √(Real.log (Fintype.card G) * ∑ i, (t i * l i) ^ 2)
          ≤ √((8 * L) ^ 2 * (Real.log (Fintype.card G) / m)) := by
            refine Real.sqrt_le_sqrt ?_
            have : (8 * L) ^ 2 * (Real.log (Fintype.card G) / m) =
                Real.log (Fintype.card G) * (64 * L ^ 2 / m) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hsq hlog.le
        _ = 8 * L * u := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc 4 * Real.exp 1 ^ 2 * √(Real.log (Fintype.card G) * ∑ i, (t i * l i) ^ 2)
        ≤ 4 * Real.exp 1 ^ 2 * (8 * L * u) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = W := by rw [hWdef]; ring
  set P := ∏ i, 2 * t i with hPdef
  have hP0 : 0 ≤ P := prod_nonneg fun i _ => (mul_pos two_pos (ht0 i)).le
  have hI1 : ∫ x in Set.Icc (-t) t, F x ≤ P * W :=
    (setIntegral_box_le hFconv hFc ht0).trans (mul_le_mul_of_nonneg_left hwid hP0)
  have hF2conv : ConvexOn ℝ Set.univ fun x => F (-x) := by
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
    have h := hFconv.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hc hac
    simpa only [smul_neg, neg_add] using h
  have hI2 : ∫ x in Set.Icc (-t) t, F (-x) ≤ P * W := by
    refine (setIntegral_box_le hF2conv (hFc.comp continuous_neg) ht0).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hP0
    have e := uniformMean_supportFunction_neg (C ∩ Set.Iic l) t
    simp only [hFdef] at e ⊢
    rw [e]
    exact hwid
  have hb1 := volume_inter_superlevel_le hFc hF0 hW0 hI1
  have hb2 := volume_inter_superlevel_le (hFc.comp continuous_neg) (fun x => hF0 (-x)) hW0 hI2
  set S₀ := Set.Icc (-t) t ∩ {x | F x < 4 * W ∧ F (-x) < 4 * W}
  have hBox : volume (Set.Icc (-t) t) = ENNReal.ofReal P := by
    rw [Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg
      (fun i _ => by simp only [Pi.neg_apply]; linarith [ht0 i])]
    congr 1
    exact prod_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
  have hS₀vol : ENNReal.ofReal (P / 2) ≤ volume S₀ := by
    have hsub : Set.Icc (-t) t ⊆ S₀ ∪ (Set.Icc (-t) t ∩ {x | 4 * W ≤ F x}) ∪
        (Set.Icc (-t) t ∩ {x | 4 * W ≤ (fun x => F (-x)) x}) := by
      intro x hx
      by_cases h1 : F x < 4 * W
      · by_cases h2 : F (-x) < 4 * W
        · exact Or.inl (Or.inl ⟨hx, h1, h2⟩)
        · exact Or.inr ⟨hx, not_lt.mp h2⟩
      · exact Or.inl (Or.inr ⟨hx, not_lt.mp h1⟩)
    have h := (measure_mono (μ := volume) hsub).trans ((measure_union_le (μ := volume) _ _).trans
      (add_le_add (measure_union_le (μ := volume) _ _) le_rfl))
    rw [hBox] at h
    have e : ENNReal.ofReal P = ENNReal.ofReal (P / 2) + ENNReal.ofReal (P / 4) +
        ENNReal.ofReal (P / 4) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [e] at h
    have h2 : ENNReal.ofReal (P / 2) + (ENNReal.ofReal (P / 4) + ENNReal.ofReal (P / 4)) ≤
        volume S₀ + (ENNReal.ofReal (P / 4) + ENNReal.ofReal (P / 4)) := by
      calc ENNReal.ofReal (P / 2) + (ENNReal.ofReal (P / 4) + ENNReal.ofReal (P / 4))
          = ENNReal.ofReal (P / 2) + ENNReal.ofReal (P / 4) + ENNReal.ofReal (P / 4) := by
            rw [add_assoc]
        _ ≤ volume S₀ + volume (Set.Icc (-t) t ∩ {x | 4 * W ≤ F x}) +
            volume (Set.Icc (-t) t ∩ {x | 4 * W ≤ (fun x => F (-x)) x}) := h
        _ ≤ volume S₀ + ENNReal.ofReal (P / 4) + ENNReal.ofReal (P / 4) :=
          add_le_add (add_le_add le_rfl hb1) hb2
        _ = volume S₀ + (ENNReal.ofReal (P / 4) + ENNReal.ofReal (P / 4)) := by rw [add_assoc]
    exact (ENNReal.add_le_add_iff_right (by simp)).mp h2
  set κ : ℝ := 2 ^ 15 * Real.exp 1 ^ 2 with hκ
  set τ : Fin m → ℝ := fun i => κ * u * L / (m * l i) with hτdef
  have hτ0 : ∀ i, 0 < τ i := fun i => div_pos (by positivity) (mul_pos hm0 (hl i))
  have hlτ : ∀ i, l i * τ i = κ * u * L / m := fun i => by
    simp only [hτdef]; field_simp [(hl i).ne']
  set K := m / 128 with hKdef
  set S := (univ : Finset (Fin m → Fin (K + 1))).filter fun k => ∑ i, (k i : ℕ) ≤ K
  set bh : (Fin m → Fin (K + 1)) → Fin m → ℝ := fun k i => τ i * ((k i : ℕ) + 1) with hbh
  have hcover : S₀ ⊆ ⋃ k ∈ S, discrepancyBody C (bh k) := by
    intro x hx
    obtain ⟨hxB, hx1, hx2⟩ := hx
    obtain ⟨r, hr1, hr2⟩ := exists_dual_of_supportFunction_lt hC hl hx1
    obtain ⟨r', hr1', hr2'⟩ := exists_dual_of_supportFunction_lt hC hl hx2
    set b : Fin m → ℝ := fun i => max 0 (max (r i) (r' i))
    have hb0 : ∀ i, 0 ≤ b i := fun i => le_max_left _ _
    have hcost : ∑ i, l i * b i ≤ 8 * W := by
      calc ∑ i, l i * b i ≤ ∑ i, (l i * |r i| + l i * |r' i|) := sum_le_sum fun i _ => by
            rw [← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (hl i).le
            refine max_le (by positivity) (max_le ?_ ?_)
            · linarith [le_abs_self (r i), abs_nonneg (r' i)]
            · linarith [le_abs_self (r' i), abs_nonneg (r i)]
        _ ≤ 4 * W + 4 * W := by rw [sum_add_distrib]; exact add_le_add hr1 hr1'
        _ = 8 * W := by ring
    have hxb : x ∈ discrepancyBody C b := by
      refine ⟨fun i => ?_, fun z hz => ?_⟩
      · have h1 := hxB.1 i
        have h2 := hxB.2 i
        simp only [Pi.neg_apply] at h1
        exact abs_le.mpr ⟨by linarith [ht1 i], by linarith [ht1 i]⟩
      · have hz0 := hC.nonneg z hz
        have h1 := hr2 z hz
        have h2 := hr2' z hz
        have hrb : ∑ i, r i * z i ≤ ∑ i, b i * z i := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (hz0 i)
        have hrb' : ∑ i, r' i * z i ≤ ∑ i, b i * z i := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (hz0 i)
        have e1 : ∑ i, (x i - r i) * z i = ∑ i, x i * z i - ∑ i, r i * z i := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
        have e2 : ∑ i, ((-x) i - r' i) * z i = -∑ i, x i * z i - ∑ i, r' i * z i := by
          rw [← sum_neg_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
        rw [e1] at h1
        rw [e2] at h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    set k : Fin m → ℕ := fun i => ⌊b i / τ i⌋₊
    have hkle : ∀ i, (k i : ℝ) ≤ b i / τ i := fun i =>
      Nat.floor_le (div_nonneg (hb0 i) (hτ0 i).le)
    have hksum : ((∑ i, k i : ℕ) : ℝ) ≤ m / 128 := by
      push_cast
      calc ∑ i, (k i : ℝ) ≤ ∑ i, b i / τ i := sum_le_sum fun i _ => hkle i
        _ = ∑ i, l i * b i * (m / (κ * u * L)) := sum_congr rfl fun i _ => by
            simp only [hτdef]; field_simp [(hl i).ne']
        _ = (∑ i, l i * b i) * (m / (κ * u * L)) := by rw [sum_mul]
        _ ≤ 8 * W * (m / (κ * u * L)) := mul_le_mul_of_nonneg_right hcost (by positivity)
        _ = m / 128 := by rw [hWdef, hκ]; field_simp; ring
    have hksumK : ∑ i, k i ≤ K := by
      rw [hKdef, Nat.le_div_iff_mul_le (by norm_num)]
      have : ((∑ i, k i : ℕ) : ℝ) * 128 ≤ m := by linarith
      exact_mod_cast this
    have hki : ∀ i, k i < K + 1 := fun i =>
      Nat.lt_succ_of_le ((single_le_sum (fun j _ => Nat.zero_le (k j)) (mem_univ i)).trans hksumK)
    refine Set.mem_iUnion₂.mpr ⟨fun i => ⟨k i, hki i⟩, mem_filter.mpr ⟨mem_univ _, hksumK⟩, ?_⟩
    refine discrepancyBody_mono hC (fun i => ?_) hxb
    simp only [hbh]
    have h1 := Nat.lt_floor_add_one (b i / τ i)
    have h2 : b i = τ i * (b i / τ i) := by field_simp [(hτ0 i).ne']
    rw [h2]
    exact (mul_le_mul_of_nonneg_left h1.le (hτ0 i).le).trans_eq rfl
  have hScard : (S.card : ℝ) ≤ (103 / 100) ^ m * (32 / 31) ^ m := by
    have h := card_filter_sum_le m K (θ := 1 / 32) (by norm_num) (by norm_num)
    have e1 : ((1 : ℝ) / 32)⁻¹ = 32 := by norm_num
    have e2 : ((1 : ℝ) - 1 / 32)⁻¹ = 32 / 31 := by norm_num
    rw [e1, e2] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num) (Nat.mul_div_le m 128)
  set V : ℝ := (2 * (63 / 64 * (31 / 32) * (100 / 103))) ^ m / 2 with hV
  have hPlow : 2 ^ m * (63 / 64 : ℝ) ^ m ≤ P := by
    rw [hPdef, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (prod_min_ge hm hl) (by positivity)
  have hSV : (S.card : ℝ) * V ≤ P / 2 := by
    have e0 : (103 / 100 : ℝ) * (32 / 31) * (2 * (63 / 64 * (31 / 32) * (100 / 103))) =
        2 * (63 / 64) := by norm_num
    have e : (103 / 100 : ℝ) ^ m * (32 / 31) ^ m * V = 2 ^ m * (63 / 64) ^ m / 2 := by
      rw [hV, ← mul_pow 2 (63 / 64 : ℝ) m, ← e0,
        mul_pow (103 / 100 * (32 / 31) : ℝ) (2 * (63 / 64 * (31 / 32) * (100 / 103))) m,
        mul_pow (103 / 100 : ℝ) (32 / 31) m]
      ring
    calc (S.card : ℝ) * V ≤ (103 / 100) ^ m * (32 / 31) ^ m * V :=
          mul_le_mul_of_nonneg_right hScard (by positivity)
      _ = 2 ^ m * (63 / 64) ^ m / 2 := e
      _ ≤ P / 2 := by linarith
  by_contra hne
  push Not at hne
  have hsmall : ∀ k ∈ S, volume (discrepancyBody C (bh k)) < ENNReal.ofReal V := by
    intro k hk
    by_contra h
    push Not at h
    have hlt := hne (bh k) (fun i => mul_nonneg (hτ0 i).le (by positivity)) h
    have hk' := (mem_filter.mp hk).2
    have e : ∑ i, l i * bh k i = κ * u * L / m * (∑ i, (k i : ℝ) + m) := by
      simp only [hbh]
      rw [mul_add, mul_sum]
      have : κ * u * L / m * (m : ℝ) = ∑ i : Fin m, κ * u * L / m := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      rw [this, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← mul_assoc, hlτ i]; ring
    have hk2 : (∑ i, (k i : ℝ)) ≤ m / 128 := by
      have : ((∑ i, (k i : ℕ) : ℕ) : ℝ) ≤ K := by exact_mod_cast hk'
      push_cast at this
      have hK : (K : ℝ) ≤ m / 128 := by
        rw [hKdef, le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self m 128
      linarith
    have hle : ∑ i, l i * bh k i ≤ 2 ^ 16 * Real.exp 1 ^ 2 * u * L := by
      rw [e]
      calc κ * u * L / m * (∑ i, (k i : ℝ) + m) ≤ κ * u * L / m * (m / 128 + m) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 ^ 8 + 2 ^ 15) * Real.exp 1 ^ 2 * u * L := by rw [hκ]; field_simp; ring
        _ ≤ 2 ^ 16 * Real.exp 1 ^ 2 * u * L := by
            have : (0 : ℝ) ≤ Real.exp 1 ^ 2 * u * L := by positivity
            nlinarith
    linarith
  have hSne : S.Nonempty := ⟨fun _ => 0, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  have h1 : volume S₀ ≤ ∑ k ∈ S, volume (discrepancyBody C (bh k)) :=
    (measure_mono hcover).trans (measure_biUnion_finset_le S _)
  have h2 : ∑ k ∈ S, volume (discrepancyBody C (bh k)) < ∑ _k ∈ S, ENNReal.ofReal V :=
    ENNReal.sum_lt_sum_of_nonempty hSne hsmall
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    at h2
  have h3 : ENNReal.ofReal (S.card * V) ≤ ENNReal.ofReal (P / 2) := ENNReal.ofReal_le_ofReal hSV
  have h4 : volume S₀ < ENNReal.ofReal (P / 2) := h1.trans_lt (h2.trans_le h3)
  exact absurd (hS₀vol.trans_lt h4) (lt_irrefl _)

end B0088
