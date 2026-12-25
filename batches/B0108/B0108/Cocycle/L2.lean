module

public import B0039.Hadamard.Basic
public import B0108.Hadamard.PointedL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Filter Topology

namespace B0108

open B0039

noncomputable section

theorem eLpNorm_two_eq_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
    (h0 : ∀ x, 0 ≤ F x) (hm : AEStronglyMeasurable F μ) (hi : Integrable (fun x => F x ^ 2) μ) :
    eLpNorm F 2 μ = ENNReal.ofReal √(∫ x, F x ^ 2 ∂μ) := by
  have hF : MemLp F 2 μ := (memLp_two_iff_integrable_sq hm).2 hi
  rw [hF.eLpNorm_eq_integral_rpow_norm two_ne_zero (by norm_num)]
  congr 1
  rw [Real.sqrt_eq_rpow, ENNReal.toReal_ofNat]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (h0 x), Real.rpow_two]
  · norm_num

theorem sqrt_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c : Ω → ℝ}
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (hc0 : ∀ x, 0 ≤ c x) (hle : ∀ x, c x ≤ a x + b x)
    (ham : AEStronglyMeasurable a μ) (hbm : AEStronglyMeasurable b μ)
    (hcm : AEStronglyMeasurable c μ) (hai : Integrable (fun x => a x ^ 2) μ)
    (hbi : Integrable (fun x => b x ^ 2) μ) (hci : Integrable (fun x => c x ^ 2) μ) :
    √(∫ x, c x ^ 2 ∂μ) ≤ √(∫ x, a x ^ 2 ∂μ) + √(∫ x, b x ^ 2 ∂μ) := by
  have h1 : eLpNorm c 2 μ ≤ eLpNorm (a + b) 2 μ :=
    eLpNorm_mono_real hcm fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc0 x)]
      exact hle x
  have h2 := h1.trans (eLpNorm_add_le (by norm_num))
  rw [eLpNorm_two_eq_sqrt hc0 hcm hci, eLpNorm_two_eq_sqrt ha0 ham hai,
    eLpNorm_two_eq_sqrt hb0 hbm hbi, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

structure L2Map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Type*) [MetricSpace Y]
    [MeasurableSpace Y] (o : Y) where
  toFun : Ω → Y
  measurable : Measurable toFun
  integrable : Integrable (fun x => dist (toFun x) o ^ 2) μ

namespace L2Map

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Type*} [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {o : Y}

theorem measurable_dist (f g : L2Map μ Y o) : Measurable fun x => dist (f.toFun x) (g.toFun x) :=
  f.measurable.dist g.measurable

theorem integrable_sq_dist (f g : L2Map μ Y o) :
    Integrable (fun x => dist (f.toFun x) (g.toFun x) ^ 2) μ := by
  refine Integrable.mono' ((f.integrable.const_mul 2).add (g.integrable.const_mul 2))
    ((f.measurable_dist g).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := sq_dist_le (f.toFun x) o (g.toFun x)
  rw [dist_comm o] at h
  exact h

instance : PseudoMetricSpace (L2Map μ Y o) where
  dist f g := √(∫ x, dist (f.toFun x) (g.toFun x) ^ 2 ∂μ)
  dist_self f := by simp
  dist_comm f g := by simp only [dist_comm]
  dist_triangle f g h := sqrt_integral_sq_le (fun x => dist_nonneg) (fun x => dist_nonneg)
    (fun x => dist_nonneg) (fun x => dist_triangle _ _ _)
    (f.measurable_dist g).aestronglyMeasurable (g.measurable_dist h).aestronglyMeasurable
    (f.measurable_dist h).aestronglyMeasurable (f.integrable_sq_dist g) (g.integrable_sq_dist h)
    (f.integrable_sq_dist h)

theorem dist_def (f g : L2Map μ Y o) :
    dist f g = √(∫ x, dist (f.toFun x) (g.toFun x) ^ 2 ∂μ) := rfl

theorem dist_sq (f g : L2Map μ Y o) :
    dist f g ^ 2 = ∫ x, dist (f.toFun x) (g.toFun x) ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem dist_eq_zero_of_ae {f g : L2Map μ Y o} (h : ∀ᵐ x ∂μ, f.toFun x = g.toFun x) :
    dist f g = 0 := by
  rw [dist_def, integral_eq_zero_of_ae (h.mono fun x hx => by simp [hx]), Real.sqrt_zero]

theorem ae_eq_of_dist_eq_zero {f g : L2Map μ Y o} (h : dist f g = 0) :
    ∀ᵐ x ∂μ, f.toFun x = g.toFun x := by
  have h1 : ∫ x, dist (f.toFun x) (g.toFun x) ^ 2 ∂μ = 0 := by
    rw [← dist_sq, h]
    norm_num
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (f.integrable_sq_dist g)).1 h1
  filter_upwards [h2] with x hx
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hx)

def const [IsFiniteMeasure μ] (y : Y) : L2Map μ Y o where
  toFun _ := y
  measurable := measurable_const
  integrable := integrable_const _

omit [BorelSpace Y] [SecondCountableTopology Y] in
theorem const_toFun [IsFiniteMeasure μ] (y : Y) (x : Ω) : (const (μ := μ) (o := o) y).toFun x = y :=
  rfl

instance instCompleteSpace [IsFiniteMeasure μ] [CompleteSpace Y] :
    CompleteSpace (L2Map μ Y o) := by
  have : Nonempty Y := ⟨o⟩
  refine EMetric.complete_of_convergent_controlled_sequences
    (fun n => ENNReal.ofReal ((1 / 8 : ℝ) ^ n)) (fun n => ENNReal.ofReal_pos.2 (by positivity))
    fun u hu => ?_
  have hd : ∀ N n m, N ≤ n → N ≤ m → dist (u n) (u m) < (1 / 8 : ℝ) ^ N := fun N n m hn hm => by
    have h := hu N n m hn hm
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h
  have hd2 : ∀ n m, n ≤ m → ∫ x, dist ((u n).toFun x) ((u m).toFun x) ^ 2 ∂μ ≤
      ((1 / 8 : ℝ) ^ n) ^ 2 := fun n m hm => by
    rw [← dist_sq]
    exact pow_le_pow_left₀ dist_nonneg (hd n n m le_rfl hm).le 2
  let E : ℕ → Set Ω := fun n =>
    {x | (1 / 4 : ℝ) ^ n ≤ dist ((u n).toFun x) ((u (n + 1)).toFun x) ^ 2}
  have hE : ∀ n, μ (E n) ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ n) := by
    intro n
    have h1 := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x => sq_nonneg (dist ((u n).toFun x) ((u (n + 1)).toFun x)))
      ((u n).integrable_sq_dist (u (n + 1))) ((1 / 4 : ℝ) ^ n)
    have h2 := hd2 n (n + 1) (Nat.le_succ n)
    have e : ((1 / 8 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n * (1 / 16 : ℝ) ^ n := by
      rw [← mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    have hpos : 0 < (1 / 4 : ℝ) ^ n := by positivity
    have h3 : μ.real (E n) ≤ (1 / 16 : ℝ) ^ n := by
      rw [e] at h2
      exact le_of_mul_le_mul_left (h1.trans h2) hpos
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E n))]
    exact ENNReal.ofReal_le_ofReal h3
  have hsum : ∑' n, μ (E n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hcauchy : ∀ᵐ x ∂μ, CauchySeq fun n => (u n).toFun x := by
    filter_upwards [ae_eventually_notMem hsum] with x hx
    refine cauchySeq_of_summable_dist (Summable.of_norm_bounded_eventually (g := fun n =>
      (1 / 2 : ℝ) ^ n) (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hx] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    have h1 : dist ((u n).toFun x) ((u (n + 1)).toFun x) ^ 2 < ((1 / 2 : ℝ) ^ n) ^ 2 := by
      have e : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [e]
      exact not_le.1 hn
    exact ((pow_lt_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h1).le
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => (u n).toFun x) atTop
      (𝓝 (limUnder atTop fun n => (u n).toFun x)) := by
    filter_upwards [hcauchy] with x hx
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hx)
  have hGm : AEMeasurable (fun x => limUnder atTop fun n => (u n).toFun x) μ :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (u n).measurable.aemeasurable) hlim
  obtain ⟨G, hGmeas, hGeq⟩ : ∃ G : Ω → Y, Measurable G ∧
      (fun x => limUnder atTop fun n => (u n).toFun x) =ᵐ[μ] G :=
    ⟨hGm.mk _, hGm.measurable_mk, hGm.ae_eq_mk⟩
  have hGae : ∀ᵐ x ∂μ, Tendsto (fun n => (u n).toFun x) atTop (𝓝 (G x)) := by
    filter_upwards [hlim, hGeq] with x h1 h2
    rwa [← h2]
  have hfatou : ∀ n, ∫⁻ x, ENNReal.ofReal (dist ((u n).toFun x) (G x) ^ 2) ∂μ ≤
      ENNReal.ofReal (((1 / 8 : ℝ) ^ n) ^ 2) := by
    intro n
    have hmeas : ∀ m, Measurable fun x =>
        ENNReal.ofReal (dist ((u n).toFun x) ((u m).toFun x) ^ 2) := fun m =>
      ENNReal.measurable_ofReal.comp (((u n).measurable_dist (u m)).pow_const 2)
    calc ∫⁻ x, ENNReal.ofReal (dist ((u n).toFun x) (G x) ^ 2) ∂μ
        = ∫⁻ x, liminf (fun m => ENNReal.ofReal (dist ((u n).toFun x) ((u m).toFun x) ^ 2))
            atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hGae] with x hx
          have ht : Tendsto (fun m => ENNReal.ofReal (dist ((u n).toFun x) ((u m).toFun x) ^ 2))
              atTop (𝓝 (ENNReal.ofReal (dist ((u n).toFun x) (G x) ^ 2))) :=
            (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds.dist hx).pow 2)
          exact ht.liminf_eq.symm
      _ ≤ liminf (fun m => ∫⁻ x, ENNReal.ofReal (dist ((u n).toFun x) ((u m).toFun x) ^ 2) ∂μ)
            atTop := lintegral_liminf_le hmeas
      _ ≤ ENNReal.ofReal (((1 / 8 : ℝ) ^ n) ^ 2) := by
          refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
          filter_upwards [eventually_ge_atTop n] with m hm
          rw [← ofReal_integral_eq_lintegral_ofReal ((u n).integrable_sq_dist (u m))
            (Eventually.of_forall fun x => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hd2 n m hm)
  have hint : ∀ n, Integrable (fun x => dist ((u n).toFun x) (G x) ^ 2) μ := fun n => by
    refine ⟨(((u n).measurable.dist hGmeas).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
    exact (hfatou n).trans_lt ENNReal.ofReal_lt_top
  let g : L2Map μ Y o := ⟨G, hGmeas, by
    refine Integrable.mono' (((hint 0).const_mul 2).add ((u 0).integrable.const_mul 2))
      ((hGmeas.dist measurable_const).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := sq_dist_le (G x) ((u 0).toFun x) o
    rw [dist_comm (G x) ((u 0).toFun x)] at h
    exact h⟩
  refine ⟨g, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num))
  have h2 : dist (u n) g ^ 2 ≤ ((1 / 8 : ℝ) ^ n) ^ 2 := by
    rw [dist_sq]
    show ∫ x, dist ((u n).toFun x) (G x) ^ 2 ∂μ ≤ _
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (hint n) (Eventually.of_forall fun x => sq_nonneg _)]
    exact hfatou n
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h2

section Mid

variable [CompleteSpace Y] [IsHadamard Y]

def midMap (f g : L2Map μ Y o) : L2Map μ Y o where
  toFun x := mid (f.toFun x) (g.toFun x)
  measurable := continuous_mid.measurable.comp (f.measurable.prodMk g.measurable)
  integrable := by
    refine Integrable.mono' ((f.integrable.div_const 2).add (g.integrable.div_const 2))
      (((continuous_mid.measurable.comp (f.measurable.prodMk g.measurable)).dist
        measurable_const).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := cn (f.toFun x) (g.toFun x) o
    have e1 : dist o (mid (f.toFun x) (g.toFun x)) = dist (mid (f.toFun x) (g.toFun x)) o :=
      dist_comm _ _
    have e2 : dist o (f.toFun x) = dist (f.toFun x) o := dist_comm _ _
    have e3 : dist o (g.toFun x) = dist (g.toFun x) o := dist_comm _ _
    rw [e1, e2, e3] at h
    show dist (mid (f.toFun x) (g.toFun x)) o ^ 2 ≤
      dist (f.toFun x) o ^ 2 / 2 + dist (g.toFun x) o ^ 2 / 2
    nlinarith [sq_nonneg (dist (f.toFun x) (g.toFun x))]

theorem dist_left_midMap (f g : L2Map μ Y o) : dist f (midMap f g) = dist f g / 2 := by
  have h : ∀ x, dist (f.toFun x) ((midMap f g).toFun x) ^ 2 =
      dist (f.toFun x) (g.toFun x) ^ 2 / 4 := fun x => by
    show dist (f.toFun x) (mid (f.toFun x) (g.toFun x)) ^ 2 = _
    rw [dist_left_mid]
    ring
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [div_pow, dist_sq, dist_sq]
  simp_rw [h, integral_div]
  norm_num

theorem dist_midMap_right (f g : L2Map μ Y o) : dist (midMap f g) g = dist f g / 2 := by
  have h : ∀ x, dist ((midMap f g).toFun x) (g.toFun x) ^ 2 =
      dist (f.toFun x) (g.toFun x) ^ 2 / 4 := fun x => by
    show dist (mid (f.toFun x) (g.toFun x)) (g.toFun x) ^ 2 = _
    rw [dist_mid_right]
    ring
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [div_pow, dist_sq, dist_sq]
  simp_rw [h, integral_div]
  norm_num

theorem cn_midMap (f g z : L2Map μ Y o) :
    dist z (midMap f g) ^ 2 ≤ dist z f ^ 2 / 2 + dist z g ^ 2 / 2 - dist f g ^ 2 / 4 := by
  have h1 := (z.integrable_sq_dist f).div_const 2
  have h2 := (z.integrable_sq_dist g).div_const 2
  have h3 := (f.integrable_sq_dist g).div_const 4
  have hm : ∫ x, dist (z.toFun x) ((midMap f g).toFun x) ^ 2 ∂μ ≤
      ∫ x, (dist (z.toFun x) (f.toFun x) ^ 2 / 2 + dist (z.toFun x) (g.toFun x) ^ 2 / 2 -
        dist (f.toFun x) (g.toFun x) ^ 2 / 4) ∂μ :=
    integral_mono (z.integrable_sq_dist (midMap f g)) ((h1.add h2).sub h3)
      fun x => cn (f.toFun x) (g.toFun x) (z.toFun x)
  have e1 : ∫ x, (dist (z.toFun x) (f.toFun x) ^ 2 / 2 + dist (z.toFun x) (g.toFun x) ^ 2 / 2 -
      dist (f.toFun x) (g.toFun x) ^ 2 / 4) ∂μ =
      ∫ x, (dist (z.toFun x) (f.toFun x) ^ 2 / 2 + dist (z.toFun x) (g.toFun x) ^ 2 / 2) ∂μ -
        ∫ x, dist (f.toFun x) (g.toFun x) ^ 2 / 4 ∂μ := integral_sub (h1.add h2) h3
  have e2 : ∫ x, (dist (z.toFun x) (f.toFun x) ^ 2 / 2 + dist (z.toFun x) (g.toFun x) ^ 2 / 2) ∂μ =
      ∫ x, dist (z.toFun x) (f.toFun x) ^ 2 / 2 ∂μ +
        ∫ x, dist (z.toFun x) (g.toFun x) ^ 2 / 2 ∂μ := integral_add h1 h2
  rw [e1, e2, integral_div, integral_div, integral_div] at hm
  rw [dist_sq, dist_sq, dist_sq, dist_sq]
  exact hm

end Mid


end L2Map

section Quotient

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Type*} [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {o : Y} [IsFiniteMeasure μ]

instance L2Map.instIsHadamard [CompleteSpace Y] [IsHadamard Y] :
    IsHadamard (SeparationQuotient (L2Map μ Y o)) where
  midpoint_cn a b := by
    obtain ⟨f, rfl⟩ := SeparationQuotient.surjective_mk a
    obtain ⟨g, rfl⟩ := SeparationQuotient.surjective_mk b
    refine ⟨SeparationQuotient.mk (L2Map.midMap f g), ?_, ?_, fun c => ?_⟩
    · rw [SeparationQuotient.dist_mk, SeparationQuotient.dist_mk, L2Map.dist_left_midMap]
    · rw [SeparationQuotient.dist_mk, SeparationQuotient.dist_mk, L2Map.dist_midMap_right]
    · obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk c
      simp only [SeparationQuotient.dist_mk]
      exact L2Map.cn_midMap f g z

end Quotient

def l2Space {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : HadamardSpace) [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] (o : Y) :
    HadamardSpace :=
  ⟨SeparationQuotient (L2Map μ Y o)⟩

end

end B0108
