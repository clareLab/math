-- Changed for B0072: ported to Lean v4.36.0 and Mathlib fc4f59e5.
module

public import SelbergOrthogonality.GapTwo.StdTiltBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology Metric

namespace Selberg.GapTwo.Std

theorem mem_tube_iff {z₀ z : ℂ} {r : ℝ} : z ∈ tube z₀ r ↔ ∃ t : ℝ, 0 ≤ t ∧ dist z (z₀ + (t:ℂ)) < r := by
  simp [tube, Metric.mem_ball]

theorem tube_open (z₀ : ℂ) (r : ℝ) : IsOpen (tube z₀ r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem tube_shift {z₀ z : ℂ} {r t : ℝ} (hz : z ∈ tube z₀ r) (ht : 0 ≤ t) : z + (t:ℂ) ∈ tube z₀ r := by
  obtain ⟨u, hu, hz⟩ := mem_tube_iff.1 hz
  refine mem_tube_iff.2 ⟨u+t, by positivity, ?_⟩
  rw [dist_eq_norm] at hz ⊢
  rw [show z + (t:ℂ) - (z₀ + ((u+t:ℝ):ℂ)) = z - (z₀ + (u:ℂ)) by push_cast; ring]
  exact hz

theorem tube_closedBall {z₀ z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ tube z₀ (r/2)) :
    closedBall z (r/4) ⊆ tube z₀ r := by
  obtain ⟨t, ht, hz⟩ := mem_tube_iff.1 hz
  intro w hw
  refine mem_tube_iff.2 ⟨t, ht, ?_⟩
  have h := mem_closedBall.1 hw
  linarith [dist_triangle w z (z₀+(t:ℂ))]

structure TubeData (z₀ : ℂ) (S r C : ℝ) (H : ℂ → ℂ → ℂ) : Prop where
  hr : 0 < r
  hC : 0 < C
  hs : ∀ z ∈ tube z₀ r, DifferentiableOn ℂ (fun s => H s z) (sStrip S)
  hz : ∀ s ∈ sStrip S, DifferentiableOn ℂ (H s) (tube z₀ r)
  bound : ∀ s ∈ sStrip S, ∀ t : ℝ, 0 ≤ t → ∀ z ∈ Metric.ball (z₀ + (t:ℂ)) r, ‖H s z‖ ≤ C * Real.exp (-t/2)

variable {z₀ : ℂ} {S r C : ℝ} {H : ℂ → ℂ → ℂ}

def cDeriv (k : ℕ) (H : ℂ → ℂ → ℂ) (s z : ℂ) : ℂ := iteratedDeriv k (H s) z

theorem TubeData.deriv_bound (D : TubeData z₀ S r C H) (k : ℕ) {s : ℂ} (hs : s ∈ sStrip S)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ Metric.ball (z₀ + (t:ℂ)) (r/2)) :
    ‖cDeriv k H s z‖ ≤ (k.factorial : ℝ) * C * Real.exp (-t/2) / (r/4)^k := by
  have hρ : 0 < r/4 := by linarith [D.hr]
  have hsub : Metric.closedBall z (r/4) ⊆ Metric.ball (z₀ + (t:ℂ)) r := by
    intro w hw
    have h1 := Metric.mem_closedBall.mp hw
    have h2 := Metric.mem_ball.mp hz
    exact Metric.mem_ball.mpr (by linarith [dist_triangle w z (z₀+(t:ℂ)), D.hr])
  have hdiff := (D.hz s hs).mono (fun w hw => mem_tube_iff.2 ⟨t, ht, Metric.mem_ball.mp (hsub hw)⟩ :
    Metric.closedBall z (r/4) ⊆ tube z₀ r)
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ
    ⟨hdiff.mono Metric.ball_subset_closedBall, hdiff.continuousOn.mono closure_ball_subset_closedBall⟩
    (fun w hw => D.bound s hs t ht w (hsub (Metric.sphere_subset_closedBall hw)))
  unfold cDeriv
  convert hb using 1; ring

theorem TubeData.deriv_z (D : TubeData z₀ S r C H) (k : ℕ) {s : ℂ} (hs : s ∈ sStrip S) :
    DifferentiableOn ℂ (cDeriv k H s) (tube z₀ (r/2)) := by
  unfold cDeriv
  rw [iteratedDeriv_eq_iterate]
  refine (((D.hz s hs).analyticOnNhd (tube_open _ _)).iterated_deriv k).differentiableOn.mono ?_
  intro z hz
  obtain ⟨t,ht,hz⟩ := mem_tube_iff.1 hz
  exact mem_tube_iff.2 ⟨t,ht, by linarith [D.hr]⟩

def circleKernel (ρ : ℝ) (k : ℕ) (θ : ℝ) : ℂ := (I * circleMap 0 ρ θ) / (circleMap 0 ρ θ)^(k+1)

theorem circleKernel_norm {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) (θ : ℝ) : ‖circleKernel ρ k θ‖ = 1 / ρ^k := by
  unfold circleKernel
  rw [norm_div, norm_mul, norm_I, one_mul, norm_pow, norm_circleMap_zero, abs_of_pos hρ, pow_succ]
  field_simp

theorem cDeriv_circle (D : TubeData z₀ S r C H) (k : ℕ) {s z : ℂ} (hs : s ∈ sStrip S)
    (hz : z ∈ tube z₀ (r/2)) :
    cDeriv k H s z = (k.factorial : ℂ) / (2*π*I) * ∫ θ in Icc (0:ℝ) (2*π),
      circleKernel (r/4) k θ * H s (z + circleMap 0 (r/4) θ) := by
  have hρ : 0 < r/4 := by linarith [D.hr]
  have h := ((D.hz s hs).mono (tube_closedBall D.hr hz)).circleIntegral_one_div_sub_center_pow_smul hρ k
  rw [circleIntegral_def_Icc] at h
  simp only [smul_eq_mul, deriv_circleMap, circleMap_sub_center] at h
  have he : ∀ θ : ℝ, (circleMap 0 (r/4) θ * I) * ((1 / circleMap 0 (r/4) θ ^ (k+1)) * H s (circleMap z (r/4) θ)) =
      circleKernel (r/4) k θ * H s (z + circleMap 0 (r/4) θ) := by
    intro θ
    rw [show circleMap z (r/4) θ = z + circleMap 0 (r/4) θ by simp only [circleMap, zero_add]]
    unfold circleKernel
    ring
  simp_rw [he] at h
  rw [h]
  unfold cDeriv
  have hπ : (2*π*I:ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp
  exact (mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero k)).symm

theorem TubeData.deriv_s (D : TubeData z₀ S r C H) (k : ℕ) {z : ℂ} (hz : z ∈ tube z₀ (r/2)) :
    DifferentiableOn ℂ (fun s => cDeriv k H s z) (sStrip S) := by
  have hρ : 0 < r/4 := by linarith [D.hr]
  have hcirc : ∀ θ : ℝ, z + circleMap 0 (r/4) θ ∈ tube z₀ r := by
    intro θ
    apply tube_closedBall D.hr hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hρ]
  obtain ⟨t, ht, htz⟩ := mem_tube_iff.1 hz
  have hcirc' : ∀ θ : ℝ, z + circleMap 0 (r/4) θ ∈ Metric.ball (z₀ + (t:ℂ)) r := by
    intro θ
    rw [dist_eq_norm] at htz
    rw [Metric.mem_ball, dist_eq_norm]
    have hh := norm_add_le (z-(z₀+(t:ℂ))) (circleMap 0 (r/4) θ)
    rw [norm_circleMap_zero, abs_of_pos hρ] at hh
    rw [show z+circleMap 0 (r/4) θ-(z₀+(t:ℂ)) = z-(z₀+(t:ℂ))+circleMap 0 (r/4) θ by ring]
    linarith [D.hr]
  have hdiff : DifferentiableOn ℂ (fun s => ∫ θ in Icc (0:ℝ) (2*π), circleKernel (r/4) k θ * H s (z + circleMap 0 (r/4) θ)) (sStrip S) := by
    apply differentiableOn_integral_of_dominated (isOpen_sStrip S) (b := fun _ => C / (r/4)^k)
    · exact integrableOn_const measure_Icc_lt_top.ne
    · intro s hs
      apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · unfold circleKernel
        apply Continuous.div (by fun_prop) (by fun_prop)
        intro θ
        apply pow_ne_zero
        intro h
        have hn := norm_circleMap_zero (r/4) θ
        rw [h, norm_zero, abs_of_pos hρ] at hn
        linarith
      · exact (D.hz s hs).continuousOn.comp_continuous (by fun_prop) hcirc
    · intro θ
      exact (D.hs _ (hcirc θ)).const_mul _
    · intro s hs θ
      rw [norm_mul, circleKernel_norm hρ]
      have hb := D.bound s hs t ht _ (hcirc' θ)
      have he : Real.exp (-t/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc _ ≤ (1/(r/4)^k) * (C*1) := by gcongr; exact hb.trans (mul_le_mul_of_nonneg_left he D.hC.le)
        _ = _ := by ring
  refine (hdiff.const_mul ((k.factorial:ℂ)/(2*π*I))).congr ?_
  intro s hs
  exact cDeriv_circle D k hs hz

theorem gamma_weight_int {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (τ-1) * Real.exp (-(b*t))) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-(b*t)) * (b*t)^(τ-1)) (Ioi 0) := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => Real.exp (-t) * t^(τ-1)) 0 hb).2 (by simpa using Real.GammaIntegral_convergent hτ)
  refine IntegrableOn.congr_fun (hi.const_mul (b^(1-τ))) (fun t ht => ?_) measurableSet_Ioi
  change 0 < t at ht
  rw [Real.mul_rpow hb.le ht.le]
  have he : b ^ (1-τ) * b ^ (τ-1) = 1 := by rw [← Real.rpow_add hb]; ring_nf; simp
  rw [show b^(1-τ) * (Real.exp (-(b*t)) * (b^(τ-1)*t^(τ-1))) = (b^(1-τ)*b^(τ-1))*(t^(τ-1)*Real.exp (-(b*t))) by ring, he, one_mul]

def fracDeriv (k : ℕ) (τ : ℝ) (H : ℂ → ℂ → ℂ) (s z : ℂ) : ℂ :=
  (-1 : ℂ)^k / (Real.Gamma τ : ℂ) * ∫ t in Ioi (0:ℝ), ((t^(τ-1):ℝ):ℂ) * cDeriv k H s (z+t)

theorem TubeData.frac_bound (D : TubeData z₀ S r C H) (k : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {s : ℂ} (hs : s ∈ sStrip S) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ Metric.ball (z₀ + (t:ℂ)) (r/2)) :
    ‖fracDeriv k τ H s z‖ ≤ ((k.factorial : ℝ) / (r/4)^k * 2^τ) * (C * Real.exp (-t/2)) := by
  have hΓ := Real.Gamma_pos_of_pos hτ
  have hC := D.hC
  have hr := D.hr
  have hz' : z ∈ tube z₀ (r/2) := mem_tube_iff.2 ⟨t,ht,mem_ball.mp hz⟩
  have hh (v : ℝ) (hv : 0 ≤ v) : z+(v:ℂ) ∈ Metric.ball (z₀+((t+v:ℝ):ℂ)) (r/2) := by
    rw [mem_ball,dist_eq_norm] at hz ⊢
    rwa [show z+(v:ℂ)-(z₀+((t+v:ℝ):ℂ)) = z-(z₀+(t:ℂ)) by push_cast; ring]
  have hbound : ∀ v ∈ Ioi (0:ℝ), ‖((v^(τ-1):ℝ):ℂ) * cDeriv k H s (z+v)‖ ≤
      ((k.factorial:ℝ) * C * Real.exp (-t/2) / (r/4)^k) * (v^(τ-1)*Real.exp (-(1/2*v))) := by
    intro v hv
    have hv0 : 0 < v := hv
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hv.le _)]
    calc _ ≤ v^(τ-1) * ((k.factorial:ℝ)*C*Real.exp (-(t+v)/2)/(r/4)^k) :=
      mul_le_mul_of_nonneg_left (D.deriv_bound k hs (add_nonneg ht hv0.le) (hh v hv0.le)) (Real.rpow_nonneg hv.le _)
      _ = _ := by rw [show -(t+v)/2 = -t/2 + -(1/2*v) by ring, Real.exp_add]; ring
  have hmeas : AEStronglyMeasurable (fun v : ℝ => ((v^(τ-1):ℝ):ℂ) * cDeriv k H s (z+v)) (volume.restrict (Ioi 0)) := by
    refine ((by fun_prop : Measurable fun v : ℝ => ((v^(τ-1):ℝ):ℂ)).aestronglyMeasurable).mul ?_
    exact (((D.deriv_z k hs).continuousOn.comp (by fun_prop) (fun v (hv : v ∈ Ioi (0:ℝ)) => tube_shift hz' hv.le)).aestronglyMeasurable measurableSet_Ioi)
  have hi := (gamma_weight_int hτ (show (0:ℝ)<1/2 by norm_num)).const_mul ((k.factorial:ℝ)*C*Real.exp (-t/2)/(r/4)^k)
  have hI := hi.mono' hmeas (ae_restrict_iff' measurableSet_Ioi |>.2 (Eventually.of_forall hbound))
  have hid := (norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0:ℝ))) (f := fun v => ((v^(τ-1):ℝ):ℂ) * cDeriv k H s (z+v))).trans
    (setIntegral_mono_on hI.norm hi measurableSet_Ioi hbound)
  unfold fracDeriv
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΓ]
  refine (mul_le_mul_of_nonneg_left hid (by positivity)).trans_eq ?_
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hτ (by norm_num : (0:ℝ)<1/2)]
  norm_num
  field_simp

theorem diff_integral_Ioi {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ → ℂ} {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ioi 0))
    (hm : ∀ s ∈ U, AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)))
    (hd : ∀ v > 0, DifferentiableOn ℂ (fun s => F s v) U)
    (hbound : ∀ᵐ v ∂volume.restrict (Ioi 0), ∀ s ∈ U, ‖F s v‖ ≤ b v) :
    DifferentiableOn ℂ (fun s => ∫ v in Ioi (0:ℝ), F s v) U := by
  let F' (s : ℂ) (v : ℝ) := if 0 < v then F s v else 0
  have he : ∀ s, F s =ᵐ[volume.restrict (Ioi 0)] F' s := by
    intro s
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    simp [F', show 0 < v from hv]
  refine (differentiableOn_integral_of_dominated_ae hU hb (fun s hs => (hm s hs).congr (he s))
    (F := F') (fun v => ?_) (by
      filter_upwards [hbound, ae_restrict_mem measurableSet_Ioi] with v hv hv0 s hs
      simpa [F', show 0 < v from hv0] using hv s hs)).congr ?_
  · by_cases hv : 0 < v
    · simpa [F', hv] using hd v hv
    · simp [F', hv]
  · intro s _
    exact integral_congr_ae (he s)

theorem TubeData.frac_s (D : TubeData z₀ S r C H) (k : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : z ∈ tube z₀ (r/2)) : DifferentiableOn ℂ (fun s => fracDeriv k τ H s z) (sStrip S) := by
  obtain ⟨t,ht,htz⟩ := mem_tube_iff.1 hz
  have hC := D.hC
  have hr := D.hr
  unfold fracDeriv
  apply DifferentiableOn.const_mul
  refine diff_integral_Ioi (isOpen_sStrip S)
    (b := fun v => ((k.factorial:ℝ)*C/(r/4)^k)*(v^(τ-1)*Real.exp (-(1/2*v)))) ?_ ?_ ?_ ?_
  · exact (gamma_weight_int hτ (by norm_num : (0:ℝ)<1/2)).const_mul _
  · intro s hs
    refine ((by fun_prop : Measurable fun v : ℝ => ((v^(τ-1):ℝ):ℂ)).aestronglyMeasurable).mul ?_
    exact ((D.deriv_z k hs).continuousOn.comp (by fun_prop) (fun v (hv : v ∈ Ioi (0:ℝ)) => tube_shift hz hv.le)).aestronglyMeasurable measurableSet_Ioi
  · intro v hv
    exact (D.deriv_s k (tube_shift hz hv.le)).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s hs
    have hv0 : 0 < v := hv
    have hzv : z+(v:ℂ) ∈ Metric.ball (z₀+((t+v:ℝ):ℂ)) (r/2) := by
      rw [Metric.mem_ball,dist_eq_norm,show z+(v:ℂ)-(z₀+((t+v:ℝ):ℂ)) = z-(z₀+(t:ℂ)) by push_cast; ring]
      simpa [dist_eq_norm] using htz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hv.le _)]
    refine (mul_le_mul_of_nonneg_left (D.deriv_bound k hs (add_nonneg ht hv0.le) hzv) (Real.rpow_nonneg hv.le _)).trans ?_
    have he : Real.exp (-(t+v)/2) ≤ Real.exp (-(1/2*v)) := Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ v^(τ-1) * ((k.factorial:ℝ)*C*Real.exp (-(1/2*v))/(r/4)^k) := by gcongr
      _ = _ := by ring

theorem TubeData.frac_z (D : TubeData z₀ S r C H) (k : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {s : ℂ} (hs : s ∈ sStrip S) : DifferentiableOn ℂ (fracDeriv k τ H s) (tube z₀ (r/2)) := by
  have hC := D.hC
  have hr := D.hr
  unfold fracDeriv
  apply DifferentiableOn.const_mul
  refine diff_integral_Ioi (tube_open _ _)
    (b := fun v => ((k.factorial:ℝ)*C/(r/4)^k)*(v^(τ-1)*Real.exp (-(1/2*v)))) ?_ ?_ ?_ ?_
  · exact (gamma_weight_int hτ (by norm_num : (0:ℝ)<1/2)).const_mul _
  · intro z hz
    refine ((by fun_prop : Measurable fun v : ℝ => ((v^(τ-1):ℝ):ℂ)).aestronglyMeasurable).mul ?_
    exact ((D.deriv_z k hs).continuousOn.comp (by fun_prop) (fun v (hv : v ∈ Ioi (0:ℝ)) => tube_shift hz hv.le)).aestronglyMeasurable measurableSet_Ioi
  · intro v hv
    exact ((D.deriv_z k hs).comp (differentiableOn_id.add_const (v:ℂ)) (fun z hz => tube_shift hz hv.le)).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv z hz
    obtain ⟨t,ht,htz⟩ := mem_tube_iff.1 hz
    have hv0 : 0 < v := hv
    have hzv : z+(v:ℂ) ∈ Metric.ball (z₀+((t+v:ℝ):ℂ)) (r/2) := by
      rw [Metric.mem_ball,dist_eq_norm,show z+(v:ℂ)-(z₀+((t+v:ℝ):ℂ)) = z-(z₀+(t:ℂ)) by push_cast; ring]
      simpa [dist_eq_norm] using htz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hv.le _)]
    refine (mul_le_mul_of_nonneg_left (D.deriv_bound k hs (add_nonneg ht hv0.le) hzv) (Real.rpow_nonneg hv.le _)).trans ?_
    have he : Real.exp (-(t+v)/2) ≤ Real.exp (-(1/2*v)) := Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ v^(τ-1) * ((k.factorial:ℝ)*C*Real.exp (-(1/2*v))/(r/4)^k) := by gcongr
      _ = _ := by ring

def jK (p : ℝ) (j : ℕ) : ℕ := ⌊p*j⌋₊ + 1

def jT (p : ℝ) (j : ℕ) : ℝ := (jK p j : ℝ) - p*j

theorem jK_bounds {p : ℝ} (hp : 0 ≤ p) (j : ℕ) : p*j < (jK p j : ℝ) ∧ (jK p j : ℝ) ≤ p*j+1 := by
  unfold jK
  push_cast
  have h : 0 ≤ p*(j:ℝ) := by positivity
  exact ⟨Nat.lt_floor_add_one _, by linarith [Nat.floor_le h]⟩

theorem jT_bounds {p : ℝ} (hp : 0 ≤ p) (j : ℕ) : 0 < jT p j ∧ jT p j ≤ 1 := by
  obtain ⟨h1,h2⟩ := jK_bounds hp j
  unfold jT
  constructor <;> linarith

theorem subfactorial_summable {p L : ℝ} (hp : 0 < p) (hp1 : p < 1) (hL : 0 ≤ L) :
    Summable (fun j : ℕ => ((jK p j).factorial : ℝ) / j.factorial * L^j) := by
  have hq : 0 < 1-p := by linarith
  obtain ⟨M : ℕ, hM0, hM⟩ : ∃ M : ℕ, 1 < (M:ℝ) ∧ 2*L < (M:ℝ)^(1-p) := by
    have h := (tendsto_rpow_atTop hq).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (eventually_gt_atTop (2*L)))
    refine ⟨max N 2, ?_, hN _ (le_max_left _ _)⟩
    exact_mod_cast (show 1 < max N 2 from lt_of_lt_of_le (by decide) (le_max_right _ _))
  have hMpos : 0 < (M:ℝ) := by linarith
  let R := L * (M:ℝ)^(-(1-p))
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R < 1 := by
    dsimp [R]
    rw [Real.rpow_neg hMpos.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hs := (summable_geometric_of_lt_one hR0 hR1).mul_left (M:ℝ)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  obtain ⟨N,hN⟩ := exists_nat_gt ((M:ℝ)/p + 1/(1-p))
  filter_upwards [eventually_ge_atTop N] with j hj
  have hj' : (N:ℝ) ≤ j := by exact_mod_cast hj
  have hMp : (M:ℝ)/p ≤ j := by linarith [show 0 ≤ 1/(1-p) by positivity]
  have h1p : 1/(1-p) ≤ j := by linarith [show 0 ≤ (M:ℝ)/p by positivity]
  have hkM : M ≤ jK p j := by
    have h := (div_le_iff₀ hp).1 hMp
    have hh : (M:ℝ) ≤ (jK p j : ℝ) := by linarith [(jK_bounds hp.le j).1]
    exact_mod_cast hh
  have hkj : jK p j ≤ j := by
    have h := (div_le_iff₀ hq).1 h1p
    have hh : (jK p j : ℝ) ≤ j := by linarith [(jK_bounds hp.le j).2]
    exact_mod_cast hh
  have hfac : (jK p j).factorial * M^(j-jK p j) ≤ j.factorial := by
    calc _ ≤ (jK p j).factorial * (jK p j+1)^(j-jK p j) := by gcongr; omega
      _ ≤ _ := by simpa [Nat.add_sub_of_le hkj] using (@Nat.factorial_mul_pow_le_factorial (jK p j) (j-jK p j))
  have hf : ((jK p j).factorial : ℝ) * (M:ℝ)^(j-jK p j : ℕ) ≤ (j.factorial:ℝ) := by exact_mod_cast hfac
  have hratio : (jK p j).factorial / (j.factorial : ℝ) ≤ (M:ℝ)^(-((j:ℝ)-jK p j)) := by
    rw [Real.rpow_neg hMpos.le, ← Nat.cast_sub hkj, Real.rpow_natCast, ← one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hf
  have hexp : -((j:ℝ)-jK p j) ≤ 1-(1-p)*j := by linarith [(jK_bounds hp.le j).2]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc _ ≤ (M:ℝ)^(-((j:ℝ)-jK p j)) * L^j := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ ≤ (M:ℝ)^(1-(1-p)*j) * L^j := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM0.le hexp) (by positivity)
    _ = (M:ℝ)*R^j := by
      rw [sub_eq_add_neg, Real.rpow_add hMpos, Real.rpow_one,
        show -((1-p)*(j:ℝ)) = (-(1-p))*(j:ℝ) by ring, Real.rpow_mul hMpos.le, Real.rpow_natCast]
      dsimp [R]
      rw [mul_pow]
      ring

def AbsCoeff (b : Coeff) : Prop := Summable fun n : ℕ => ‖LSeries.term b (2:ℂ) n‖

theorem rd_ge_one (A : Archimedean) (hd : 0 < A.degree) {n : ℕ} (hn : n ≠ 0) : 1 ≤ rd A n := by
  unfold rd
  exact Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn) (by positivity)

theorem damped_summable {b : Coeff} (hb : AbsCoeff b) {A : Archimedean} (hd : 0 < A.degree)
    (s : ℂ) (v : ℝ) {q : ℝ} (hq : 0 < q) :
    Summable fun n : ℕ => ‖LSeries.term b s n‖ * (rd A n)^v * Real.exp (-(q*rd A n)) := by
  obtain ⟨M,hM,hB⟩ := poly_le_exp (c := q) (B := max (A.degree*(2-s.re)+v) 0) hq
  refine Summable.of_norm_bounded (hb.mul_left M) (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hx := rd_pos A hn
  have hx1 := rd_ge_one A hd hn
  have hn1 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have heq : (rd A n)^A.degree = (n:ℝ) := by unfold rd; rw [← Real.rpow_mul hn1.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), LSeries.norm_term_eq, LSeries.norm_term_eq]
  simp only [hn, ite_false]
  have hre : (2:ℂ).re = 2 := by norm_num
  rw [hre]
  have hh : (n:ℝ)^2 / (n:ℝ)^s.re * rd A n ^ v = rd A n ^ (A.degree*(2-s.re)+v) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hn1, ← heq, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    norm_num
  have hh' : (rd A n) ^ (A.degree*(2-s.re)+v) ≤ M * Real.exp (q*rd A n) := by
    refine (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ (0:ℝ))).trans ?_
    exact (Real.rpow_le_rpow hx.le (by linarith) (le_max_right _ _)).trans (hB _ hx.le)
  have hn2 : 0 < (n:ℝ)^2 := by positivity
  have hp : 0 < (n:ℝ)^s.re := Real.rpow_pos_of_pos hn1 _
  have hh'' : rd A n ^ (A.degree*(2-s.re)+v) * Real.exp (-(q*rd A n)) ≤ M := by
    refine (mul_le_mul_of_nonneg_right hh' (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hh''' : ‖b n‖ / (n:ℝ)^s.re * rd A n ^ v * Real.exp (-(q*rd A n)) =
      ‖b n‖ / (n:ℝ)^2 * (rd A n ^ (A.degree*(2-s.re)+v) * Real.exp (-(q*rd A n))) := by rw [← hh]; field_simp
  rw [hh''', mul_comm M]
  rw [show (n:ℝ)^(2:ℝ) = (n:ℝ)^(2:ℕ) by exact Real.rpow_natCast _ 2]
  exact mul_le_mul_of_nonneg_left hh'' (show 0 ≤ ‖b n‖ / (n:ℝ)^2 by positivity)

def dTerm (b : Coeff) (A : Archimedean) (s z : ℂ) (k n : ℕ) : ℂ :=
  LSeries.term b s n * (-(rd A n : ℂ))^k * cexp (-(rd A n : ℂ)*z)

theorem dTerm_norm (b : Coeff) (A : Archimedean) (s z : ℂ) (k n : ℕ) :
    ‖dTerm b A s z k n‖ = ‖LSeries.term b s n‖ * rd A n ^ k * Real.exp (-(z.re*rd A n)) := by
  unfold dTerm
  rw [norm_mul,norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ rd A n from Real.rpow_nonneg (Nat.cast_nonneg n) _),Complex.norm_exp]
  simp [Complex.mul_re,mul_comm]

theorem smTw_dTerm_zero (b : Coeff) (A : Archimedean) (s z : ℂ) : smTw b A z s = ∑' n, dTerm b A s z 0 n := by
  unfold smTw LSeries
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dTerm]
  rw [dTerm,LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,pow_zero,mul_one,show -(z*(rd A n:ℂ)) = -(rd A n:ℂ)*z by ring]
  ring

theorem dTerm_iterated {b : Coeff} (hb : AbsCoeff b) {A : Archimedean} (hd : 0 < A.degree)
    (s : ℂ) (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv k (fun w => smTw b A w s) z = ∑' n, dTerm b A s z k n := by
  induction k generalizing z with
  | zero => simpa using smTw_dTerm_zero b A s z
  | succ k ih =>
    rw [iteratedDeriv_succ]
    let U : Set ℂ := {w | z.re/2 < w.re}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hzU : z ∈ U := by change z.re/2 < z.re; linarith
    have heq : iteratedDeriv k (fun w => smTw b A w s) =ᶠ[𝓝 z] fun w => ∑' n, dTerm b A s w k n := by
      filter_upwards [hU.mem_nhds hzU] with w hw
      have hw' : z.re/2 < w.re := hw
      exact ih (by linarith)
    rw [heq.deriv_eq]
    have hs := damped_summable hb hd s k (show 0 < z.re/2 by linarith)
    simp only [Real.rpow_natCast] at hs
    have hsum := Complex.hasSum_deriv_of_summable_norm hs (F := fun n w => dTerm b A s w k n)
      (fun n => by unfold dTerm; fun_prop) hU (fun n w hw => by
        rw [dTerm_norm]
        have hw' : z.re/2 < w.re := hw
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hw'.le (show 0 ≤ rd A n from Real.rpow_nonneg (Nat.cast_nonneg n) _)))) (mul_nonneg (norm_nonneg _) (pow_nonneg (show 0 ≤ rd A n from Real.rpow_nonneg (Nat.cast_nonneg n) _) _))) hzU
    rw [← hsum.tsum_eq]
    refine tsum_congr fun n => ?_
    unfold dTerm
    have hD : HasDerivAt (fun w : ℂ => cexp (-(rd A n : ℂ)*w)) (cexp (-(rd A n : ℂ)*z)*(-(rd A n:ℂ))) z := by
      simpa using ((hasDerivAt_id z).const_mul (-(rd A n:ℂ))).cexp
    rw [(hD.const_mul _).deriv,pow_succ]
    ring

theorem frac_eq {b : Coeff} (hb : AbsCoeff b) {A : Archimedean} (hd : 0 < A.degree)
    (D : TubeData z₀ S r C H) (he : ∀ s ∈ sStrip S, ∀ z ∈ tube z₀ r, 0 < z.re → H s z = smTw b A z s)
    (k : ℕ) {τ : ℝ} (hτ : 0 < τ) {s z : ℂ} (hs : s ∈ sStrip S) (hz : z ∈ tube z₀ (r/2)) (hzr : 0 < z.re) :
    fracDeriv k τ H s z = ∑' n, LSeries.term b s n * ((rd A n ^ ((k:ℝ)-τ):ℝ):ℂ) * cexp (-(rd A n:ℂ)*z) := by
  have hΓ := Real.Gamma_pos_of_pos hτ
  let F : ℕ → ℝ → ℂ := fun n t => ((t^(τ-1):ℝ):ℂ) * dTerm b A s (z+t) k n
  let L : ℕ → ℝ := fun n => ‖LSeries.term b s n‖ * rd A n^k * Real.exp (-(z.re*rd A n))
  have hnF : ∀ n t, 0 < t → ‖F n t‖ = L n * (t^(τ-1)*Real.exp (-(rd A n*t))) := by
    intro n t ht
    unfold F L
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.le _), dTerm_norm,Complex.add_re,Complex.ofReal_re,show -((z.re+t)*rd A n) = -(z.re*rd A n)+-(rd A n*t) by ring,Real.exp_add]
    ring
  have hFint : ∀ n, IntegrableOn (F n) (Ioi 0) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : F 0 = 0 := by funext t; simp [F,dTerm]
      rw [h0]; exact integrable_zero _ _ _
    refine ((gamma_weight_int hτ (rd_pos A hn)).const_mul (L n)).mono' (by unfold F dTerm; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hnF n t ht).le
  have hFsum : Summable fun n => ∫ t in Ioi (0:ℝ), ‖F n t‖ := by
    refine ((damped_summable hb hd s ((k:ℝ)-τ) hzr).mul_right (Real.Gamma τ)).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F,dTerm]
    have hx := rd_pos A hn
    have heq : ∫ t in Ioi (0:ℝ), ‖F n t‖ = L n * ((1/rd A n)^τ * Real.Gamma τ) := by
      rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hτ hx, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => hnF n t ht)
    rw [heq, one_div, Real.inv_rpow hx.le]
    unfold L
    rw [← Real.rpow_natCast, Real.rpow_sub hx]
    ring
  have hFexpr : ∀ t ∈ Ioi (0:ℝ), ((t^(τ-1):ℝ):ℂ) * cDeriv k H s (z+t) = ∑' n, F n t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hztr : 0 < (z+(t:ℂ)).re := by simp; linarith
    have hzt : z+(t:ℂ) ∈ tube z₀ r := tube_closedBall D.hr (tube_shift hz ht.le) (Metric.mem_closedBall_self (by linarith [D.hr]))
    have hev : H s =ᶠ[𝓝 (z+(t:ℂ))] fun w => smTw b A w s := by
      filter_upwards [((tube_open z₀ r).inter (isOpen_lt continuous_const Complex.continuous_re)).mem_nhds ⟨hzt,hztr⟩] with w hw
      exact he s hs w hw.1 hw.2
    unfold cDeriv
    rw [hev.iteratedDeriv_eq k,dTerm_iterated hb hd s k hztr,tsum_mul_left]
  have hsingle : ∀ n, (-1:ℂ)^k / (Real.Gamma τ:ℂ) * (∫ t in Ioi (0:ℝ), F n t) =
      LSeries.term b s n * ((rd A n ^ ((k:ℝ)-τ):ℝ):ℂ) * cexp (-(rd A n:ℂ)*z) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F,dTerm]
    have hx := rd_pos A hn
    have hI : ∫ t in Ioi (0:ℝ), F n t = (LSeries.term b s n * (-(rd A n:ℂ))^k * cexp (-(rd A n:ℂ)*z)) *
        (((1/rd A n)^τ * Real.Gamma τ : ℝ):ℂ) := by
      have hi : (∫ t in Ioi (0:ℝ), ((t ^ (τ-1) * Real.exp (-(rd A n*t)) : ℝ):ℂ)) =
          ((∫ t in Ioi (0:ℝ), t ^ (τ-1) * Real.exp (-(rd A n*t)) : ℝ):ℂ) := integral_complex_ofReal
      rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hτ hx, ← hi, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      unfold F dTerm
      rw [show -(rd A n:ℂ)*(z+t) = -(rd A n:ℂ)*z + (-(rd A n*t:ℝ):ℂ) by push_cast; ring, Complex.exp_add]
      have hcast : ((t ^ (τ-1) * Real.exp (-(rd A n*t)) : ℝ):ℂ) = ((t ^ (τ-1):ℝ):ℂ) * cexp (-(rd A n:ℂ)*(t:ℂ)) := by push_cast; congr 1; ring_nf
      rw [hcast]
      push_cast
      ring_nf
    rw [hI,one_div,Real.inv_rpow hx.le,Complex.ofReal_mul,Complex.ofReal_inv]
    have hp : (-(rd A n:ℂ))^k = (-1:ℂ)^k * ((rd A n ^ (k:ℝ):ℝ):ℂ) := by rw [Real.rpow_natCast,Complex.ofReal_pow,← mul_pow,neg_one_mul]
    rw [hp,Real.rpow_sub hx,Complex.ofReal_div]
    have hΓ0 : (Real.Gamma τ:ℂ) ≠ 0 := by exact_mod_cast hΓ.ne'
    have hpow0 : ((rd A n^τ:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hx τ).ne'
    have hsign : (-1:ℂ)^k * (-1:ℂ)^k = 1 := by rw [← mul_pow]; norm_num
    calc _ = ((-1:ℂ)^k * (-1:ℂ)^k) * (LSeries.term b s n * ((rd A n ^ (k:ℝ):ℝ):ℂ) / ((rd A n ^ τ:ℝ):ℂ) * cexp (-(rd A n:ℂ)*z)) := by field_simp
      _ = _ := by rw [hsign, one_mul]; ring
  unfold fracDeriv
  rw [setIntegral_congr_fun measurableSet_Ioi hFexpr,← integral_tsum_of_summable_integral_norm hFint hFsum,← tsum_mul_left]
  exact tsum_congr hsingle

def multCoeff (b : Coeff) (A : Archimedean) (p : ℝ) (c : ℂ) : Coeff :=
  ⟨fun n => b n * cexp (c * ((rd A n^p : ℝ):ℂ)), by simp⟩

def multiTerm (b : Coeff) (A : Archimedean) (p : ℝ) (c s z : ℂ) (n j : ℕ) : ℂ :=
  c^j / (j.factorial:ℂ) * (LSeries.term b s n * ((rd A n^(p*j):ℝ):ℂ) * cexp (-(rd A n:ℂ)*z))

theorem multiTerm_row (b : Coeff) (A : Archimedean) (p : ℝ) (c s z : ℂ) (n : ℕ) :
    (Summable fun j => ‖multiTerm b A p c s z n j‖) ∧
    (∑' j, ‖multiTerm b A p c s z n j‖) = ‖LSeries.term b s n‖ * Real.exp (-(z.re*rd A n)) * Real.exp (‖c‖*rd A n^p) ∧
    (∑' j, multiTerm b A p c s z n j) = LSeries.term (multCoeff b A p c) s n * cexp (-(rd A n:ℂ)*z) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [multiTerm]
  have hx := rd_pos A hn
  have hreal : ∀ j : ℕ, rd A n^(p*j) = (rd A n^p)^j := by
    intro j; rw [Real.rpow_mul hx.le, Real.rpow_natCast]
  have hnorm : ∀ j : ℕ, ‖multiTerm b A p c s z n j‖ =
      (‖LSeries.term b s n‖ * Real.exp (-(z.re*rd A n))) * ((‖c‖*rd A n^p)^j / (j.factorial:ℝ)) := by
    intro j
    unfold multiTerm
    rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx _),Complex.norm_exp,hreal,mul_pow]
    simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
    ring_nf
  have hc : ∀ j : ℕ, multiTerm b A p c s z n j =
      (LSeries.term b s n * cexp (-(rd A n:ℂ)*z)) * ((c*((rd A n^p:ℝ):ℂ))^j / (j.factorial:ℂ)) := by
    intro j
    rw [multiTerm,hreal,Complex.ofReal_pow,mul_pow]
    ring
  refine ⟨((Real.summable_pow_div_factorial _).mul_left _).congr (fun j => (hnorm j).symm), ?_, ?_⟩
  · simp_rw [hnorm]
    rw [tsum_mul_left,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  · simp_rw [hc]
    rw [tsum_mul_left]
    have he := congrFun (Complex.exp_eq_exp_ℂ.trans (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ))) (c*((rd A n^p:ℝ):ℂ))
    rw [← he]
    rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn]
    change _ = b n * cexp (c * ((rd A n^p:ℝ):ℂ)) / (n:ℂ)^s * cexp (-(rd A n:ℂ)*z)
    ring

theorem multiTerm_summable {b : Coeff} (hb : AbsCoeff b) {A : Archimedean} (hd : 0 < A.degree)
    {p : ℝ} (_hp : 0 < p) (hp1 : p < 1) (c s : ℂ) {z : ℂ} (hz : 0 < z.re) :
    Summable fun i : ℕ × ℕ => multiTerm b A p c s z i.1 i.2 := by
  apply summable_norm_iff.mp
  rw [summable_prod_of_nonneg (fun i => norm_nonneg _)]
  refine ⟨fun n => (multiTerm_row b A p c s z n).1, ?_⟩
  simp_rw [(multiTerm_row b A p c s z _).2.1]
  have ht : Tendsto (fun n : ℕ => rd A n) atTop atTop := (tendsto_rpow_atTop (show 0 < 1/A.degree by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun n : ℕ => ‖c‖ * (rd A n)^(p-1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 1-p by linarith)).comp ht
    simpa only [neg_sub, mul_zero, Function.comp_apply] using h.const_mul ‖c‖
  have hh := hlim.eventually (gt_mem_nhds (show 0 < z.re/2 by linarith))
  have Hsum := damped_summable hb hd s 0 (show 0 < z.re/2 by linarith)
  simp only [Real.rpow_zero, mul_one] at Hsum
  refine Summable.of_norm_bounded_eventually_nat Hsum ?_
  filter_upwards [hh,eventually_gt_atTop 0] with n hn hn0
  have hx := rd_pos A hn0.ne'
  have he : ‖c‖ * rd A n^p ≤ z.re/2 * rd A n := by
    have h := mul_le_mul_of_nonneg_right hn.le hx.le
    have heq : rd A n^(p-1)*rd A n = rd A n^p := by
      calc _ = rd A n^(p-1)*rd A n^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx]; ring_nf
    rwa [mul_assoc,heq] at h
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_assoc,← Real.exp_add]
  gcongr
  linarith

def multBound (r p : ℝ) (c : ℂ) (j : ℕ) : ℝ := ‖c‖^j / (j.factorial:ℝ) * ((jK p j).factorial / (r/4)^(jK p j)*2^(jT p j))

theorem multBound_nonneg {r p : ℝ} (hr : 0 < r) (c : ℂ) (j : ℕ) : 0 ≤ multBound r p c j := by unfold multBound; positivity

theorem multBound_summable {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1) (c : ℂ) : Summable (multBound r p c) := by
  let L := max 1 (1/(r/4))
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 1/(r/4) ≤ L := le_max_right _ _
  refine Summable.of_norm_bounded_eventually_nat ((subfactorial_summable hp hp1 (L := ‖c‖*L) (by positivity)).mul_left 2) ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(1-p))
  filter_upwards [eventually_ge_atTop N] with j hj
  have hj' : (N:ℝ) ≤ j := by exact_mod_cast hj
  have hh : 1 ≤ (1-p)*(j:ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < 1-p)).1 (show 1/(1-p) ≤ j by linarith) |>.trans_eq
    ring
  have hkj : jK p j ≤ j := by
    have : (jK p j:ℝ) ≤ j := by linarith [(jK_bounds hp.le j).2]
    exact_mod_cast this
  have hpow : 1/(r/4)^(jK p j) ≤ L^j := by
    rw [← one_div_pow]
    exact (pow_le_pow_left₀ (by positivity) hL' _).trans (pow_le_pow_right₀ hL hkj)
  have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (jT_bounds hp.le j).2
  rw [Real.rpow_one] at h2
  rw [Real.norm_eq_abs,abs_of_nonneg (multBound_nonneg hr c j)]
  unfold multBound
  calc _ = ‖c‖^j / (j.factorial:ℝ) * ((jK p j).factorial * (1/(r/4)^(jK p j))*2^(jT p j)) := by ring
    _ ≤ ‖c‖^j / (j.factorial:ℝ) * ((jK p j).factorial * L^j * 2) := by gcongr
    _ = _ := by rw [mul_pow]; ring

def multFamily (p : ℝ) (c : ℂ) (H : ℂ → ℂ → ℂ) (s z : ℂ) : ℂ :=
  ∑' j : ℕ, c^j / j.factorial * fracDeriv (jK p j) (jT p j) H s z

theorem multFamily_data (D : TubeData z₀ S r C H) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (c : ℂ) :
    ∃ C' : ℝ, TubeData z₀ S (r/2) C' (multFamily p c H) := by
  have hr := D.hr
  have hC := D.hC
  let B := multBound r p c
  have hbs := multBound_summable hr hp hp1 c
  have hb0 : ∀ j, 0 ≤ B j := multBound_nonneg hr c
  have hsum0 : 0 ≤ ∑' j, B j := tsum_nonneg hb0
  have hbound : ∀ s ∈ sStrip S, ∀ t ≥ (0:ℝ), ∀ z ∈ Metric.ball (z₀+(t:ℂ)) (r/2), ∀ j,
      ‖c^j / (j.factorial:ℂ) * fracDeriv (jK p j) (jT p j) H s z‖ ≤ C * Real.exp (-t/2) * B j := by
    intro s hs t ht z hz j
    rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (D.frac_bound (jK p j) (jT_bounds hp.le j).1 hs ht hz) (by positivity)).trans_eq ?_
    unfold B multBound
    ring
  have hb : ∀ s ∈ sStrip S, ∀ z ∈ tube z₀ (r/2), ∀ j, ‖c^j / (j.factorial:ℂ) * fracDeriv (jK p j) (jT p j) H s z‖ ≤ C * B j := by
    intro s hs z hz j
    obtain ⟨t, ht, hz⟩ := mem_tube_iff.1 hz
    have he : Real.exp (-t/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (hbound s hs t ht z (Metric.mem_ball.mpr hz) j).trans (by simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) (hb0 j))
  refine ⟨C*((∑' j,B j)+1), ⟨by positivity, by positivity, ?_, ?_, ?_⟩⟩
  · intro z hz
    exact Complex.differentiableOn_tsum_of_summable_norm (hbs.mul_left C)
      (fun j => (D.frac_s (jK p j) (jT_bounds hp.le j).1 hz).const_mul _) (isOpen_sStrip S) (fun j s hs => hb s hs z hz j)
  · intro s hs
    exact Complex.differentiableOn_tsum_of_summable_norm (hbs.mul_left C)
      (fun j => (D.frac_z (jK p j) (jT_bounds hp.le j).1 hs).const_mul _) (tube_open _ _) (fun j z hz => hb s hs z hz j)
  · intro s hs t ht z hz
    unfold multFamily
    have hn : Summable fun j : ℕ => ‖c^j / (j.factorial:ℂ) * fracDeriv (jK p j) (jT p j) H s z‖ := by
      refine Summable.of_norm_bounded (hbs.mul_left (C * Real.exp (-t/2))) fun j => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact hbound s hs t ht z hz j
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    refine (Summable.tsum_le_tsum (hbound s hs t ht z hz) hn (hbs.mul_left _)).trans ?_
    rw [tsum_mul_left]
    nlinarith [Real.exp_nonneg (-t/2), mul_nonneg hC.le (Real.exp_nonneg (-t/2))]

theorem multFamily_eq {b : Coeff} (hb : AbsCoeff b) {A : Archimedean} (hd : 0 < A.degree)
    (D : TubeData z₀ S r C H) (he : ∀ s ∈ sStrip S, ∀ z ∈ tube z₀ r, 0 < z.re → H s z = smTw b A z s)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (c : ℂ) {s z : ℂ} (hs : s ∈ sStrip S) (hz : z ∈ tube z₀ (r/2)) (hzr : 0 < z.re) :
    multFamily p c H s z = smTw (multCoeff b A p c) A z s := by
  unfold multFamily
  have h : ∀ j : ℕ, c^j / (j.factorial:ℂ) * fracDeriv (jK p j) (jT p j) H s z = ∑' n, multiTerm b A p c s z n j := by
    intro j
    rw [frac_eq hb hd D he _ (jT_bounds hp.le j).1 hs hz hzr, ← tsum_mul_left]
    have hh : (jK p j : ℝ) - jT p j = p*j := by unfold jT; ring
    simp only [hh,multiTerm]
  simp_rw [h]
  rw [Summable.tsum_comm (f := fun n j => multiTerm b A p c s z n j) (multiTerm_summable hb hd hp hp1 c s hzr)]
  simp_rw [(multiTerm_row b A p c s z _).2.2]
  rw [smTw_dTerm_zero]
  simp [dTerm]

end Selberg.GapTwo.Std
