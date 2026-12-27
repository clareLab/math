module

public import B0142.Gaussian.Moments
public import B0142.Quantile.Affine
public import B0142.Stein.Inequality

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology Finset

theorem integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 1) := by
  refine (integrable_one_add_abs_pow_mul_exp k 0).mono'
    (by fun_prop : Continuous fun z : ℝ ↦ z ^ k).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [zero_mul, exp_zero, mul_one, Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg z]) k

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem integral_pow_of_map {X : Ω → ℝ} (hX : Measurable X) {σ : ℝ}
    (hlaw : P.map X = (gaussianReal 0 1).map fun z ↦ σ * z) (k : ℕ) :
    Integrable (fun ω ↦ X ω ^ k) P ∧
      ∫ ω, X ω ^ k ∂P = σ ^ k * ∫ z, z ^ k ∂gaussianReal 0 1 := by
  have hm : Measurable fun z : ℝ ↦ σ * z := measurable_id.const_mul σ
  have hpow : Measurable fun x : ℝ ↦ x ^ k := measurable_id.pow_const k
  have hi : Integrable (fun x : ℝ ↦ x ^ k) (P.map X) := by
    rw [hlaw, integrable_map_measure hpow.aestronglyMeasurable hm.aemeasurable]
    exact ((integrable_pow_gaussianReal k).const_mul (σ ^ k)).congr
      (ae_of_all _ fun z ↦ by simp [Function.comp, mul_pow])
  refine ⟨(integrable_map_measure hpow.aestronglyMeasurable hX.aemeasurable).1 hi, ?_⟩
  rw [← integral_map hX.aemeasurable hpow.aestronglyMeasurable, hlaw,
    integral_map hm.aemeasurable hpow.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only
  ring

theorem sum_sq_integral_mul_le_four {ζ : Ω → Fin n → ℝ} {U : Ω → ℝ} (hU : Measurable U)
    (hζ : Measurable ζ) (hU2 : Integrable (fun ω ↦ U ω ^ 2) P)
    (hU2le : ∫ ω, U ω ^ 2 ∂P ≤ 2)
    (hgauss : ∀ w : Fin n → ℝ, ∃ σ : ℝ,
      P.map (fun ω ↦ ∑ i, w i * ζ ω i) = (gaussianReal 0 1).map fun z ↦ σ * z)
    (hcq : ∀ w : Fin n → ℝ, ConvexOn ℝ univ (fun z ↦ quantile
      (P.map fun ω ↦ U ω - (∑ i, ζ ω i ^ 2) / 2 + ∑ i, w i * ζ ω i) (normalCDF z))) :
    ∑ i, ∑ j, (∫ ω, ζ ω i * ζ ω j ∂P) ^ 2 ≤ 4 := by
  choose σ hσ using hgauss
  set L : (Fin n → ℝ) → Ω → ℝ := fun w ω ↦ ∑ i, w i * ζ ω i with hL
  have hLm : ∀ w, Measurable (L w) := fun w ↦
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul ((measurable_pi_apply i).comp hζ)
  have hLadd : ∀ a b ω, L (a + b) ω = L a ω + L b ω := fun a b ω ↦ by
    simp only [hL, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hLsub : ∀ a b ω, L (a - b) ω = L a ω - L b ω := fun a b ω ↦ by
    simp only [hL, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hLsmul : ∀ (c : ℝ) a ω, L (c • a) ω = c * L a ω := fun c a ω ↦ by
    simp only [hL, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hLe : ∀ i ω, L (Pi.single i 1) ω = ζ ω i := fun i ω ↦ by
    simp only [hL]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hmom := fun w k ↦ integral_pow_of_map (hLm w) (hσ w) k
  set q : (Fin n → ℝ) → ℝ := fun w ↦ ∫ ω, L w ω ^ 2 ∂P with hq
  have hq2 : ∀ w, q w = σ w ^ 2 := fun w ↦ by
    show ∫ ω, L w ω ^ 2 ∂P = σ w ^ 2
    rw [(hmom w 2).2, integral_sq_gaussianReal, mul_one]
  have hq4 : ∀ w, ∫ ω, L w ω ^ 4 ∂P = 3 * q w ^ 2 := fun w ↦ by
    rw [(hmom w 4).2, integral_pow_four_gaussianReal, hq2]
    ring
  have i2 : ∀ w, Integrable (fun ω ↦ L w ω ^ 2) P := fun w ↦ (hmom w 2).1
  have i4 : ∀ w, Integrable (fun ω ↦ L w ω ^ 4) P := fun w ↦ (hmom w 4).1
  set C : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun a b ↦ ∫ ω, L a ω * L b ω ∂P with hC
  have hprod : ∀ a b, Integrable (fun ω ↦ L a ω * L b ω) P ∧
      C a b = (q (a + b) - q (a - b)) / 4 := by
    intro a b
    have e : ∀ ω, L a ω * L b ω = (L (a + b) ω ^ 2 - L (a - b) ω ^ 2) / 4 := fun ω ↦ by
      rw [hLadd, hLsub]
      ring
    have hi : Integrable (fun ω ↦ (L (a + b) ω ^ 2 - L (a - b) ω ^ 2) / 4) P :=
      ((i2 _).sub (i2 _)).div_const 4
    refine ⟨hi.congr (ae_of_all _ fun ω ↦ (e ω).symm), ?_⟩
    simp only [hC]
    simp_rw [e]
    rw [integral_div, integral_sub (i2 _) (i2 _)]
  have hpar : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b := by
    intro a b
    simp only [hq]
    rw [← integral_add (i2 _) (i2 _), ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((i2 _).const_mul 2) ((i2 _).const_mul 2)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [hLadd, hLsub]
    ring
  have hfour : ∀ a b, Integrable (fun ω ↦ L a ω ^ 2 * L b ω ^ 2) P ∧
      ∫ ω, L a ω ^ 2 * L b ω ^ 2 ∂P = q a * q b + 2 * C a b ^ 2 := by
    intro a b
    have e : ∀ ω, L a ω ^ 2 * L b ω ^ 2 = (L (a + b) ω ^ 4 + L (a - b) ω ^ 4 -
        2 * L a ω ^ 4 - 2 * L b ω ^ 4) / 12 := fun ω ↦ by
      rw [hLadd, hLsub]
      ring
    have j1 : Integrable (fun ω ↦ L (a + b) ω ^ 4 + L (a - b) ω ^ 4) P := (i4 _).add (i4 _)
    have j2 : Integrable (fun ω ↦ L (a + b) ω ^ 4 + L (a - b) ω ^ 4 - 2 * L a ω ^ 4) P :=
      j1.sub ((i4 _).const_mul 2)
    have j3 : Integrable (fun ω ↦ L (a + b) ω ^ 4 + L (a - b) ω ^ 4 - 2 * L a ω ^ 4 -
        2 * L b ω ^ 4) P := j2.sub ((i4 _).const_mul 2)
    refine ⟨(j3.div_const 12).congr (ae_of_all _ fun ω ↦ (e ω).symm), ?_⟩
    simp_rw [e]
    rw [integral_div, integral_sub j2 ((i4 _).const_mul 2), integral_sub j1 ((i4 _).const_mul 2),
      integral_add (i4 _) (i4 _), integral_const_mul, integral_const_mul, hq4, hq4, hq4, hq4,
      (hprod a b).2]
    have := hpar a b
    have h1 : q (a + b) ^ 2 + q (a - b) ^ 2 =
        ((q (a + b) + q (a - b)) ^ 2 + (q (a + b) - q (a - b)) ^ 2) / 2 := by ring
    rw [this] at h1
    nlinarith [h1]
  set e : Fin n → Fin n → ℝ := fun i ↦ Pi.single i 1 with he
  have hLe2 : ∀ i ω, L (e i) ω = ζ ω i := fun i ω ↦ hLe i ω
  have hζi : ∀ i, (fun ω ↦ ζ ω i) = L (e i) := fun i ↦ funext fun ω ↦ (hLe i ω).symm
  set c : Fin n → Fin n → ℝ := fun i j ↦ ∫ ω, ζ ω i * ζ ω j ∂P with hc
  have hcC : ∀ i j, c i j = C (e i) (e j) := fun i j ↦ by
    simp only [hc, hC, hLe2]
  have hcq' : ∀ i, c i i = q (e i) := fun i ↦ by
    simp only [hc, hq, hLe2, sq]
  set S : Ω → ℝ := fun ω ↦ ∑ i, ζ ω i ^ 2 with hS
  set m := ∑ i, c i i with hm
  have iζ2 : ∀ i, Integrable (fun ω ↦ ζ ω i ^ 2) P := fun i ↦ by
    simpa only [hLe2] using i2 (e i)
  have iS : Integrable S P := integrable_finsetSum _ fun i _ ↦ iζ2 i
  have hSint : ∫ ω, S ω ∂P = m := by
    rw [integral_finsetSum _ fun i _ ↦ iζ2 i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hc, sq]
  have iζ4 : ∀ i j, Integrable (fun ω ↦ ζ ω i ^ 2 * ζ ω j ^ 2) P := fun i j ↦ by
    simpa only [hLe2] using (hfour (e i) (e j)).1
  have hS2e : ∀ ω, S ω ^ 2 = ∑ i, ∑ j, ζ ω i ^ 2 * ζ ω j ^ 2 := fun ω ↦ by
    show (∑ i, ζ ω i ^ 2) ^ 2 = _
    rw [sq, Finset.sum_mul_sum]
  have iS2 : Integrable (fun ω ↦ S ω ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      iζ4 i j).congr
      (ae_of_all _ fun ω ↦ (hS2e ω).symm)
  have hS2int : ∫ ω, S ω ^ 2 ∂P = m ^ 2 + 2 * ∑ i, ∑ j, c i j ^ 2 := by
    simp_rw [hS2e]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ iζ4 i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ iζ4 _ j]
    have h1 : ∀ i j, ∫ ω, ζ ω i ^ 2 * ζ ω j ^ 2 ∂P = c i i * c j j + 2 * c i j ^ 2 := by
      intro i j
      have := (hfour (e i) (e j)).2
      simp only [hLe2] at this
      rw [this, hcq', hcq', hcC]
    simp_rw [h1]
    rw [hm, sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  set V : Ω → ℝ := fun ω ↦ U ω - S ω / 2 with hV
  have hVm : Measurable V := by
    have : Measurable S := Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hζ).pow_const 2
    exact hU.sub (this.div_const 2)
  have iV2 : Integrable (fun ω ↦ V ω ^ 2) P := by
    refine ((hU2.const_mul 2).add (iS2.const_mul 2)).mono' (hVm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [hV, Pi.add_apply]
    nlinarith [sq_nonneg (U ω + S ω / 2), sq_nonneg (S ω)]
  have hstein : ∀ i, 0 ≤ ∫ ω, (ζ ω i ^ 2 - c i i) * V ω ∂P := by
    intro i
    rcases (show 0 ≤ c i i from by rw [hcq']; exact integral_nonneg fun _ ↦ sq_nonneg _)
      |>.eq_or_lt with h0 | hpos
    · have hz : (fun ω ↦ ζ ω i ^ 2) =ᵐ[P] 0 := by
        refine (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) (iζ2 i)).1 ?_
        rw [h0]
        simp only [hc, sq]
      rw [integral_eq_zero_of_ae (hz.mono fun ω hω ↦ by
        simp only [Pi.zero_apply] at hω ⊢
        rw [hω, ← h0]
        ring)]
    · set r := √(c i i) with hr
      have hr0 : 0 < r := Real.sqrt_pos.2 hpos
      have hr2 : r ^ 2 = c i i := Real.sq_sqrt hpos.le
      set w : Fin n → ℝ := r⁻¹ • e i with hw
      have hLw : ∀ ω, L w ω = ζ ω i / r := fun ω ↦ by
        rw [hw, hLsmul, hLe2]
        ring
      have hσw : σ w ^ 2 = 1 := by
        rw [← hq2, hq]
        simp_rw [hLw, div_pow]
        rw [integral_div, hr2]
        have : ∫ ω, ζ ω i ^ 2 ∂P = c i i := by simp only [hc, sq]
        rw [this, div_self hpos.ne']
      have hYlaw : P.map (L w) = gaussianReal 0 1 := by
        rw [hσ w, gaussianReal_map_const_mul, mul_zero]
        congr
        ext
        simp [hσw]
      have hcqs : ∀ s > 0, ConvexOn ℝ univ
          (fun z ↦ quantile (P.map fun ω ↦ L w ω + s * V ω) (normalCDF z)) := by
        intro s hs
        have h := convexOn_quantile_normalCDF_map_affine hs 0 (hcq (s⁻¹ • w))
        have hF : Measurable fun ω ↦ U ω - (∑ i, ζ ω i ^ 2) / 2 + ∑ j, (s⁻¹ • w) j * ζ ω j :=
          hVm.add (hLm _)
        rw [Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ s * x + 0) hF] at h
        convert h using 3
        congr 1
        funext ω
        simp only [Function.comp, hV, hS]
        have := hLsmul s⁻¹ w ω
        simp only [hL] at this
        rw [this]
        field_simp
        ring
      have key := integral_sq_sub_one_mul_nonneg_of_convexOn_quantile (hLm w) hVm hYlaw iV2 hcqs
      have e2 : (fun ω ↦ (ζ ω i ^ 2 - c i i) * V ω) =
          fun ω ↦ c i i * ((L w ω ^ 2 - 1) * V ω) := by
        funext ω
        rw [hLw, div_pow, hr2]
        field_simp
      rw [e2, integral_const_mul]
      exact mul_nonneg hpos.le key
  have iζV : ∀ i, Integrable (fun ω ↦ (ζ ω i ^ 2 - c i i) * V ω) P := fun i ↦ by
    refine integrable_mul_of_sq (((measurable_pi_apply i).comp hζ).pow_const 2 |>.sub
      measurable_const).aestronglyMeasurable hVm.aestronglyMeasurable ?_ iV2
    have hm' : Measurable fun ω ↦ (ζ ω i ^ 2 - c i i) ^ 2 :=
      (((measurable_pi_apply i).comp hζ).pow_const 2 |>.sub measurable_const).pow_const 2
    refine (((iζ4 i i).const_mul 2).add (integrable_const (2 * c i i ^ 2))).mono'
      hm'.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (ζ ω i ^ 2 + c i i)]
  have hcov : 0 ≤ ∫ ω, (S ω - m) * V ω ∂P := by
    have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hstein i
    rw [← integral_finsetSum _ fun i _ ↦ iζV i] at h
    convert h using 2
    funext ω
    simp only [hS, hm]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  set κ := ∫ ω, U ω ∂P with hκ
  set a := κ - m / 2 with ha
  have iU : Integrable U P := integrable_of_sq hU.aestronglyMeasurable hU2
  have iV : Integrable V P := integrable_of_sq hVm.aestronglyMeasurable iV2
  have i1 : Integrable (fun ω ↦ (V ω - a) ^ 2) P := by
    refine ((iV2.const_mul 2).add (integrable_const (2 * a ^ 2))).mono'
      ((hVm.sub measurable_const).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (V ω + a)]
  have iSV : Integrable (fun ω ↦ (S ω - m) * V ω) P := by
    have h := integrable_finsetSum _ fun i (_ : i ∈ Finset.univ) ↦ iζV i
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [hS, hm]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  have iSm : Integrable (fun ω ↦ S ω - m) P := iS.sub (integrable_const m)
  have iSm2 : Integrable (fun ω ↦ (S ω - m) ^ 2) P := by
    refine ((iS2.add (iS.const_mul (-2 * m))).add (integrable_const (m ^ 2))).congr
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hpt : ∀ ω, U ω ^ 2 = (V ω - a) ^ 2 + (S ω - m) * V ω - a * (S ω - m) +
      (S ω - m) ^ 2 / 4 + 2 * κ * U ω - κ ^ 2 := fun ω ↦ by
    simp only [hV, ha]
    ring
  have hvar : ∫ ω, (S ω - m) ^ 2 ∂P = 2 * ∑ i, ∑ j, c i j ^ 2 := by
    have e : ∀ ω, (S ω - m) ^ 2 = S ω ^ 2 + (-2 * m) * S ω + m ^ 2 := fun ω ↦ by ring
    simp_rw [e]
    have j1 : Integrable (fun ω ↦ S ω ^ 2 + (-2 * m) * S ω) P := iS2.add (iS.const_mul _)
    rw [integral_add j1 (integrable_const _),
      integral_add iS2 (iS.const_mul _), integral_const_mul, hS2int, hSint]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hSm0 : ∫ ω, (S ω - m) ∂P = 0 := by
    rw [integral_sub iS (integrable_const m), hSint]
    simp
  have hUint : ∫ ω, U ω ^ 2 ∂P = ∫ ω, (V ω - a) ^ 2 ∂P + ∫ ω, (S ω - m) * V ω ∂P -
      a * ∫ ω, (S ω - m) ∂P + (∫ ω, (S ω - m) ^ 2 ∂P) / 4 + 2 * κ * κ - κ ^ 2 := by
    simp_rw [hpt]
    rw [integral_sub, integral_add, integral_add, integral_sub, integral_add, integral_const_mul,
      integral_div, integral_const_mul]
    · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, ← hκ]
    all_goals first
      | exact i1
      | exact iSV
      | exact iSm.const_mul a
      | exact iSm2.div_const 4
      | exact iU.const_mul _
      | exact integrable_const _
      | exact i1.add iSV
      | exact (i1.add iSV).sub (iSm.const_mul a)
      | exact ((i1.add iSV).sub (iSm.const_mul a)).add (iSm2.div_const 4)
      | exact (((i1.add iSV).sub (iSm.const_mul a)).add (iSm2.div_const 4)).add
          (iU.const_mul _)
  rw [hSm0, hvar] at hUint
  have hI1 : 0 ≤ ∫ ω, (V ω - a) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith [sq_nonneg κ]

end B0142
