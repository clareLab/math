module

public import SelbergOrthogonality.DensityUpper.Core
public import SelbergOrthogonality.DensityUpper.Exponent
public import SelbergOrthogonality.OffLine.Moments
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section
open Real Filter Set Metric MeasureTheory
open scoped ENNReal
namespace Selberg

theorem zeroCount_nonneg (g : ℂ → ℂ) (σ T : ℝ) : 0 ≤ zeroCount g σ T := by
  unfold zeroCount
  exact finsum_nonneg fun ρ => finsum_nonneg fun _ => Nat.cast_nonneg _

theorem Continuation.trivial_count {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (ha1 : a 1 = 1) (he : GlobalEuler a) {σ : ℝ} (hσ : 1 / 2 ≤ σ)
    {η : ℝ} (hη : 0 < η) : PB (fun T => zeroCount g σ T) (1 + η) := by
  obtain ⟨K₀, hK₀, hdisc⟩ := h.zeros_disc ha1 he
  have hT : PB (fun T => T) 1 :=
    (PB.rpow 1).of_le (Eventually.of_forall fun T => by rw [Real.rpow_one])
  have hP := ((PB.const (K₀ * ((2 - 1 / 4) * (7 / 2)) / (π * (1 / 8) ^ 2))).mul
    (PB.logAffine hη)).mul hT
  refine (hP.mono (by linarith)).of_le' ?_
  filter_upwards [eventually_ge_atTop 4] with T hT4
  rw [abs_of_nonneg (zeroCount_nonneg g σ T)]
  set E := {z : ℂ | 1 / 4 ≤ z.re ∧ z.re ≤ 2 ∧ T / 2 < z.im ∧ z.im ≤ 4 * T ∧
      Real.exp (-1) < ‖(fun _ : ℂ => (1 : ℂ)) z‖} with hEdef
  have hEm : MeasurableSet E := by
    have e : E = {z : ℂ | 1 / 4 ≤ z.re} ∩ {z : ℂ | z.re ≤ 2} ∩ {z : ℂ | T / 2 < z.im} ∩
        {z : ℂ | z.im ≤ 4 * T} ∩ {z : ℂ | Real.exp (-1) < ‖(fun _ : ℂ => (1 : ℂ)) z‖} := by
      ext z
      simp only [hEdef, mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [e]
    exact ((((measurableSet_le measurable_const Complex.measurable_re).inter
      (measurableSet_le Complex.measurable_re measurable_const)).inter
      (measurableSet_lt measurable_const Complex.measurable_im)).inter
      (measurableSet_le Complex.measurable_im measurable_const)).inter
      (measurableSet_lt measurable_const measurable_const)
  have hslice : ∀ x ∈ Icc (1 / 4 : ℝ) 2, volume {t : ℝ | line x t ∈ E} ≤
      ENNReal.ofReal (4 * T - T / 2) := by
    intro x _
    calc volume {t : ℝ | line x t ∈ E} ≤ volume (Ioc (T / 2) (4 * T)) := by
          apply measure_mono
          intro t ht
          simp only [hEdef, Set.mem_ofPred_eq, line_re, line_im] at ht
          exact ⟨ht.2.2.1, ht.2.2.2.1⟩
      _ = ENNReal.ofReal (4 * T - T / 2) := Real.volume_Ioc
  have hvol := volume_le_of_slices (u := 1 / 4) (w := 2) hEm (by linarith)
    (fun z hz => ⟨hz.1, hz.2.1⟩) hslice
  have hc := count_detect (R := fun _ => (1 : ℂ)) (σ := σ) (u := 1 / 4) (T := T) (r := 1 / 8)
    (L := 0) (δ := 1) h.entire hK₀.le hdisc (fun s hs => h.ne_zero_right he hs) (by norm_num)
    (by linarith) (by norm_num) hT4 one_pos le_rfl (by nlinarith)
    analyticOnNhd_const (fun _ _ => by simp) (fun z _ _ _ _ => by simp) hvol
  refine hc.trans (le_of_eq ?_)
  have hπ : 0 < π := Real.pi_pos
  field_simp
  ring

theorem Continuation.density_core {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (hmem : Member a) {D e₀ : ℝ} (hD : 3 ≤ D) (he₀ : e₀ ≤ D / 2)
    (he₀0 : 0 ≤ e₀)
    (hrd : ∀ η : ℝ, 0 < η → ∃ C₀ : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in T..2 * T, ‖value m g (line (1 / 2) t)‖ ^ 2 ≤ C₀ * T ^ (e₀ + η))
    {σ u b η : ℝ} (huσ : u < σ) (hσ : σ ≤ 1) (hDu : D * (1 - u) < 1)
    (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hη : 0 < η) :
    PB (fun T => zeroCount g σ T)
      (D * (1 - u) + 4 * b + (10 + 4 * D + 12 * ((⌈1 / (2 * b)⌉₊ : ℝ) + 1)) * η) := by
  obtain ⟨ha1, hR, he, -⟩ := (member_iff_selbergClass a).mp hmem
  obtain ⟨θ, Cθ, bθ, -, hμ⟩ := hmem.inverse
  set μ := complete (fun p => logCoeff (fun j => -bθ p j)) with hμdef
  have hμms : MeanSquare μ := hmem.meanSquare_inverse hμ
  obtain ⟨Cμ, hCμ, hμlin⟩ := hμms.linear_bound
  have hHm : MeanSquare (absC a * absC μ) :=
    (hR.meanSquare.of_le fun n => (norm_absC a n).le).mul (hμms.of_le fun n => (norm_absC μ n).le)
  obtain ⟨K₀, hK₀, hdisc⟩ := h.zeros_disc ha1 he
  obtain ⟨Cg, hCg, kg, hpoly⟩ := h.regularized_polynomial_on_strip ha1 0 2
  set kmax := ⌈1 / (2 * b)⌉₊ with hkmax
  obtain ⟨Kp, hKp0, hKp⟩ := piece_measure hμ hHm hη kmax
  obtain ⟨C₀, hC₀⟩ := hrd η hη
  have ha0 : 0 < 1 - u := by linarith
  have ha3 : 3 * (1 - u) < 1 := by nlinarith
  have hu : 1 / 2 < u := by linarith
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨C₁, hC₁, hfirst⟩ := h.first_term ha1 hR hu ⌈D / 2⌉₊ (le_max_right C₀ 0)
    (by linarith : 0 ≤ e₀ + η)
    (fun T hT => (hC₀ T hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith) _)))
  refine (growth_bound (K₀ := K₀) (Cg := Cg) (C₁ := C₁) (Kp := Kp) (Cμ := Cμ) (kg := kg)
    (kmax := kmax) hCg.le hCμ hD huσ hσ hDu hb hb2 hη).of_le' ?_
  filter_upwards [eventually_ge_atTop 16] with T hT
  rw [abs_of_nonneg (zeroCount_nonneg g σ T)]
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hX1 : 1 ≤ T ^ b := Real.one_le_rpow hT1 hb.le
  have hXY : T ^ b ≤ T ^ (D / 2) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hTY : T ≤ T ^ (D / 2) := by
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (D / 2) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hY1 : 1 ≤ T ^ (D / 2) := by linarith
  have hYB : T ^ (D / 2) ≤ T ^ ⌈D / 2⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (Nat.le_ceil _)
  have hδ : 0 < η * Real.log T := mul_pos hη hlogT
  have hJ1 : 1 ≤ ⌈D * Real.log T⌉₊ + 3 := by omega
  have hx0 : 0 ≤ D * Real.log T := mul_nonneg hD0 hlogT.le
  have hY2 : T ^ (D / 2) ≤ (2 : ℝ) ^ ⌈D * Real.log T⌉₊ := by
    have hl2 := Real.log_two_gt_d9
    calc T ^ (D / 2) = Real.exp (Real.log T * (D / 2)) := Real.rpow_def_of_pos hT0 _
      _ ≤ Real.exp (Real.log 2 * (D * Real.log T)) := by
          apply Real.exp_le_exp.mpr
          nlinarith
      _ = (2 : ℝ) ^ (D * Real.log T) := (Real.rpow_def_of_pos two_pos _).symm
      _ ≤ (2 : ℝ) ^ (⌈D * Real.log T⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ ⌈D * Real.log T⌉₊ := Real.rpow_natCast _ _
  have hXJ : 6 * T ^ b * T ^ (D / 2) ≤ T ^ b * 2 ^ (⌈D * Real.log T⌉₊ + 3) := by
    rw [pow_add]
    nlinarith
  have hMB : Cμ * (T ^ b + 1) ^ 2 ≤ (Cμ + 1) * (T ^ b + 1) ^ 2 := by nlinarith [sq_nonneg (T ^ b + 1)]
  have hMB0 : 0 < (Cμ + 1) * (T ^ b + 1) ^ 2 := by positivity
  have hl2T : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have he1 : Real.exp (-(η * Real.log T)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hW1 : 1 ≤ 4 * ((⌈D * Real.log T⌉₊ + 3 : ℕ) : ℝ) / Real.exp (-(η * Real.log T)) := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    have : (1 : ℝ) ≤ ((⌈D * Real.log T⌉₊ + 3 : ℕ) : ℝ) := by exact_mod_cast hJ1
    nlinarith
  have hTX : √T ≤ (T ^ b) ^ (kmax + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    apply Real.rpow_le_rpow_of_exponent_le hT1
    have hc := Nat.le_ceil (1 / (2 * b))
    have h12 : b * (1 / (2 * b)) = 1 / 2 := by field_simp
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hc hb.le]
  have hB₂0 : 0 ≤ Kp * Real.log (2 * T) *
      ((6 * T ^ b * T ^ (D / 2)) ^ (2 * (1 - u) + η) *
          (4 * ((⌈D * Real.log T⌉₊ + 3 : ℕ) : ℝ) / Real.exp (-(η * Real.log T))) ^ (2 * (kmax + 1)) +
        T ^ (3 * (1 - u)) * (6 * T ^ b * T ^ (D / 2)) ^ (3 * η) *
          (4 * ((⌈D * Real.log T⌉₊ + 3 : ℕ) : ℝ) / Real.exp (-(η * Real.log T))) ^
            (6 * (kmax + 1))) := by positivity
  refine h.count_bound he hμ hK₀.le hdisc hCμ hμlin hCg.le hpoly hu huσ hσ (by linarith) hX1 hXY
    hJ1 hXJ hδ hMB hMB0 hB₂0 ?_ ?_
  · intro v hv1 hv2
    refine (hfirst T hT (T ^ (D / 2)) hY1 hYB v hv1 hv2).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC₁
    have e1 : (T ^ (D / 2)) ^ (1 - 2 * v) * T ^ (e₀ + η) = T ^ (D / 2 * (1 - 2 * v) + (e₀ + η)) := by
      rw [← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
    rw [e1]
    have : T ^ (D / 2 * (1 - 2 * v) + (e₀ + η)) ≤ T ^ (D * (1 - u) + η) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by nlinarith [mul_le_mul_of_nonneg_left hv1 hD0])
    linarith
  · intro v hv1 _ j _
    exact hKp T (T ^ b) (T ^ (D / 2)) v _ u j hT1 hX1 hXY hTY hv1 ha3 ha0 hW1 hTX

theorem Continuation.density_exponent {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (hmem : Member a) {D e₀ : ℝ} (hD : 3 ≤ D) (he₀ : e₀ ≤ D / 2)
    (he₀0 : 0 ≤ e₀)
    (hrd : ∀ η : ℝ, 0 < η → ∃ C₀ : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in T..2 * T, ‖value m g (line (1 / 2) t)‖ ^ 2 ≤ C₀ * T ^ (e₀ + η))
    {σ ε : ℝ} (hσ1 : σ ≤ 1) (hε : 0 < ε) (hcase : D * (1 - σ) + ε / 2 < 1) :
    PB (fun T => zeroCount g σ T) (D * (1 - σ) + ε / 2) := by
  have hD0 : 0 < D := by linarith
  have hε2 : ε < 2 := by nlinarith
  set u := σ - ε / (4 * D) with hu
  set b := ε / 32 with hb
  set κ := 10 + 4 * D + 12 * ((⌈1 / (2 * b)⌉₊ : ℝ) + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  set η := ε / (8 * κ) with hη
  have hη0 : 0 < η := by positivity
  have huσ : u < σ := by
    rw [hu]
    have : 0 < ε / (4 * D) := by positivity
    linarith
  have hDu1 : D * (1 - u) = D * (1 - σ) + ε / 4 := by rw [hu]; field_simp; ring
  have hDu : D * (1 - u) < 1 := by rw [hDu1]; linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb2 : b ≤ 1 / 2 := by rw [hb]; linarith
  have hcore := h.density_core (b := b) (η := η) hmem hD he₀ he₀0 hrd huσ hσ1 hDu hb0 hb2 hη0
  refine hcore.mono ?_
  have hκη : κ * η = ε / 8 := by rw [hη]; field_simp
  rw [hDu1]
  have : (10 + 4 * D + 12 * ((⌈1 / (2 * b)⌉₊ : ℝ) + 1)) * η = ε / 8 := by
    rw [← hκ, hκη]
  rw [this, hb]
  linarith

theorem densityUpper_proved : DensityUpperTheorem := by
  intro a ha d hd A m g h σ hσ0 hσ1 ε hε
  obtain ⟨A', m', g', h', hdeg⟩ := hd
  have hmem : Member a := (member_iff_selbergClass a).mpr ha
  obtain ⟨ha1, hR, he, -⟩ := ha
  set D := max 3 d with hDdef
  have hD : 3 ≤ D := le_max_left _ _
  have hdD : d ≤ D := le_max_right _ _
  have hrd : ∀ η : ℝ, 0 < η → ∃ C₀ : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in T..2 * T, ‖value m g (line (1 / 2) t)‖ ^ 2 ≤
        C₀ * T ^ (max 1 (d * (1 - 1 / 2)) + η) := by
    intro η hη
    obtain ⟨C, hC⟩ := h'.rd_moments_line ha1 hR (σ := 1 / 2) (by norm_num) (by norm_num) hη
    refine ⟨C, fun T hT => ?_⟩
    have heq : ∀ t : ℝ, value m g (line (1 / 2) t) = value m' g' (line (1 / 2) t) := by
      intro t
      apply value_eq_of_series h.entire h'.entire h.series h'.series
      intro h1
      have := congrArg Complex.re h1
      rw [line_re, Complex.one_re] at this
      norm_num at this
    simp_rw [heq]
    rw [← hdeg]
    exact hC T hT
  have he₀ : max 1 (d * (1 - 1 / 2)) ≤ D / 2 := by
    apply max_le <;> linarith
  have he₀0 : 0 ≤ max 1 (d * (1 - 1 / 2)) := le_trans zero_le_one (le_max_left _ _)
  by_cases hcase : 1 ≤ D * (1 - σ) + ε / 2
  · refine ((h.trivial_count ha1 he hσ0 (half_pos hε)).mono ?_).bound
    have : 1 - ε / 2 ≤ min 1 (D * (1 - σ)) := le_min (by linarith) (by linarith)
    linarith
  push Not at hcase
  refine ((h.density_exponent hmem hD he₀ he₀0 hrd hσ1 hε hcase).mono ?_).bound
  have hmin : min 1 (D * (1 - σ)) = D * (1 - σ) := min_eq_right (by linarith)
  rw [hmin]
  linarith

theorem zeroCount_transfer {a : Coeff} {A : Archimedean} {m : ℕ} {g' : ℂ → ℂ}
    (h' : Continuation a A m g') {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s)) {σ T : ℝ} (hT : 0 < T) :
    zeroCount g σ T = zeroCount g' σ T := by
  have hid : g' = fun s => g s * (s - 1) ^ m := by
    apply entire_identity h'.entire (by fun_prop) (z := 2)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with s hs
    have hs' : 1 < s.re := hs
    have hn : (s - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr fun h1 => by
      rw [h1] at hs'; simp at hs')
    have := (h'.series s hs').LSeries_eq.symm.trans (hgs s hs').LSeries_eq
    rw [div_eq_iff hn] at this
    exact this
  have hpow : ∀ ρ : ℂ, ρ ≠ 1 → (ρ - 1) ^ m ≠ 0 := fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr hρ)
  have hord : ∀ ρ : ℂ, ρ ≠ 1 → analyticOrderNatAt g' ρ = analyticOrderNatAt g ρ := by
    intro ρ hρ
    have e : g' = g * fun s => (s - 1) ^ m := by rw [hid]; rfl
    have han : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ m) ρ := by fun_prop
    unfold analyticOrderNatAt
    rw [e, analyticOrderAt_mul (hg.analyticAt ρ) han,
      (han.analyticOrderAt_eq_zero).mpr (hpow ρ hρ), add_zero]
  have hzero : ∀ ρ : ℂ, ρ ≠ 1 → (g' ρ = 0 ↔ g ρ = 0) := by
    intro ρ hρ
    rw [hid]
    simp only [mul_eq_zero, hpow ρ hρ, or_false]
  unfold zeroCount
  apply finsum_congr
  intro ρ
  by_cases hρ : T ≤ ρ.im
  · have hρ1 : ρ ≠ 1 := by
      intro h1
      rw [h1, Complex.one_im] at hρ
      linarith
    rw [hzero ρ hρ1, hord ρ hρ1]
  · simp [hρ]

theorem densityUpper_entire {a : Coeff} (hS : SelbergClass a) {d : ℝ} (hd : HasDegree a d)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s))
    {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ T in Filter.atTop, zeroCount g σ T ≤ C * T ^ (min 1 (max 3 d * (1 - σ)) + ε) := by
  obtain ⟨A, m, g', h', hdeg⟩ := hd
  obtain ⟨C, hC⟩ := densityUpper_proved a hS d ⟨A, m, g', h', hdeg⟩ A m g' h' σ hσ0 hσ1 ε hε
  refine ⟨C, ?_⟩
  filter_upwards [hC, Filter.eventually_gt_atTop 0] with T h1 h2
  rw [zeroCount_transfer h' hg hgs h2]
  exact h1

end Selberg
