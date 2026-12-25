module

public import B0121.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace B0121

open MeasureTheory Real Set
open scoped ENNReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def rayIntegral (f : V → ℝ≥0∞) (u : V) : ℝ≥0∞ :=
  ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (Module.finrank ℝ V - 1)) * f (ρ • u)

def sphericalShell : Set V := {u | 1 < ‖u‖ ∧ ‖u‖ ≤ 2}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem measurableSet_sphericalShell : MeasurableSet (sphericalShell : Set V) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

theorem lintegral_comp_smul_of_pos {f : V → ℝ≥0∞} (hf : Measurable f) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ u, f (ρ • u) = ENNReal.ofReal (ρ ^ Module.finrank ℝ V)⁻¹ * ∫⁻ v, f v := by
  rw [← lintegral_map hf (measurable_const_smul ρ), Measure.map_addHaar_smul volume hρ.ne',
    lintegral_smul_measure, abs_of_pos (inv_pos.2 (pow_pos hρ _)), smul_eq_mul]

theorem ennreal_cancel {a b c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ∞) (h : a * c ≤ b * c) : a ≤ b :=
  calc a = a * c * c⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel h0 ht, mul_one]
    _ ≤ b * c * c⁻¹ := by gcongr
    _ = b := by rw [mul_assoc, ENNReal.mul_inv_cancel h0 ht, mul_one]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem lintegral_inv_indicator_sphericalShell {v : V} (hv : v ≠ 0) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ⁻¹ * sphericalShell.indicator 1 (ρ⁻¹ • v) =
      ENNReal.ofReal (log 2) := by
  have hm : 0 < ‖v‖ := norm_pos_iff.2 hv
  have e : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal ρ⁻¹ * sphericalShell.indicator 1 (ρ⁻¹ • v) =
      (Ico (‖v‖ / 2) ‖v‖).indicator (fun ρ ↦ ENNReal.ofReal ρ⁻¹) ρ := by
    intro ρ hρ
    have hρ' : (0 : ℝ) < ρ := hρ
    have hiff : ρ⁻¹ • v ∈ sphericalShell ↔ ρ ∈ Ico (‖v‖ / 2) ‖v‖ := by
      simp only [sphericalShell, mem_ofPred_eq, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hρ', mem_Ico]
      rw [lt_inv_mul_iff₀ hρ', inv_mul_le_iff₀ hρ']
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
    by_cases h : ρ ∈ Ico (‖v‖ / 2) ‖v‖
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h), Pi.one_apply, mul_one]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h), mul_zero]
  have hsub : Ico (‖v‖ / 2) ‖v‖ ⊆ Ioi (0 : ℝ) := fun ρ hρ ↦
    lt_of_lt_of_le (by positivity) hρ.1
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_indicator measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico, inter_eq_left.2 hsub,
    setLIntegral_congr Ico_ae_eq_Ioc]
  have hint : IntegrableOn (fun ρ : ℝ ↦ ρ⁻¹) (Ioc (‖v‖ / 2) ‖v‖) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le (by positivity) hx.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun ρ hρ ↦
      inv_nonneg.2 (le_trans (by positivity) hρ.1.le)),
    ← intervalIntegral.integral_of_le (by linarith), integral_inv_of_pos (by positivity) hm]
  congr 2
  field_simp

theorem lintegral_mul_log_two (hd : 1 ≤ Module.finrank ℝ V) {f : V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, f v) * ENNReal.ofReal (log 2) = ∫⁻ u, sphericalShell.indicator (rayIntegral f) u := by
  set d := Module.finrank ℝ V
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le zero_lt_one hd)
  have hS := measurableSet_sphericalShell (V := V)
  have hI : Measurable (sphericalShell.indicator (1 : V → ℝ≥0∞)) := measurable_one.indicator hS
  have h1 : ∀ u, sphericalShell.indicator (rayIntegral f) u = ∫⁻ ρ in Ioi (0 : ℝ),
      sphericalShell.indicator 1 u * (ENNReal.ofReal (ρ ^ (d - 1)) * f (ρ • u)) := by
    intro u
    by_cases hu : u ∈ sphericalShell
    · simp only [indicator_of_mem hu, Pi.one_apply, one_mul, rayIntegral, d]
    · simp only [indicator_of_notMem hu, zero_mul, lintegral_zero]
  simp_rw [h1]
  rw [lintegral_lintegral_swap ((hI.comp measurable_fst).mul
    ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
      (hf.comp (measurable_snd.smul measurable_fst)))).aemeasurable]
  have h2 : ∀ ρ ∈ Ioi (0 : ℝ), ∫⁻ u, sphericalShell.indicator 1 u *
      (ENNReal.ofReal (ρ ^ (d - 1)) * f (ρ • u)) =
      ∫⁻ v, ENNReal.ofReal ρ⁻¹ * sphericalShell.indicator 1 (ρ⁻¹ • v) * f v := by
    intro ρ hρ
    have hρ' : (0 : ℝ) < ρ := hρ
    have hG : Measurable fun v : V ↦ sphericalShell.indicator 1 (ρ⁻¹ • v) *
        (ENNReal.ofReal (ρ ^ (d - 1)) * f v) :=
      (hI.comp (measurable_const_smul ρ⁻¹)).mul (measurable_const.mul hf)
    have key := lintegral_comp_smul_of_pos hG hρ'
    simp only [inv_smul_smul₀ hρ'.ne'] at key
    rw [key, ← lintegral_const_mul _ hG]
    have hc : ENNReal.ofReal (ρ ^ d)⁻¹ * ENNReal.ofReal (ρ ^ (d - 1)) = ENNReal.ofReal ρ⁻¹ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e : ρ ^ d = ρ ^ (d - 1) * ρ := by rw [← pow_succ, Nat.sub_add_cancel hd]
      rw [e]
      field_simp
    refine lintegral_congr fun v ↦ ?_
    calc ENNReal.ofReal (ρ ^ d)⁻¹ * (sphericalShell.indicator 1 (ρ⁻¹ • v) *
          (ENNReal.ofReal (ρ ^ (d - 1)) * f v)) =
        ENNReal.ofReal (ρ ^ d)⁻¹ * ENNReal.ofReal (ρ ^ (d - 1)) *
          sphericalShell.indicator 1 (ρ⁻¹ • v) * f v := by ring
      _ = _ := by rw [hc]
  rw [setLIntegral_congr_fun measurableSet_Ioi h2]
  rw [lintegral_lintegral_swap (((ENNReal.measurable_ofReal.comp measurable_fst.inv).mul
    (hI.comp (measurable_fst.inv.smul measurable_snd))).mul (hf.comp measurable_snd)).aemeasurable]
  have h3 : ∀ v, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ⁻¹ * sphericalShell.indicator 1 (ρ⁻¹ • v) *
      f v = f v * ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ⁻¹ *
        sphericalShell.indicator 1 (ρ⁻¹ • v) := by
    intro v
    have hm : Measurable fun ρ : ℝ ↦ ENNReal.ofReal ρ⁻¹ * sphericalShell.indicator 1 (ρ⁻¹ • v) :=
      (ENNReal.measurable_ofReal.comp measurable_inv).mul (hI.comp (measurable_inv.smul_const v))
    rw [lintegral_mul_const _ hm, mul_comm]
  simp_rw [h3]
  rw [← lintegral_mul_const _ hf]
  have h0 : ∀ᵐ v : V, v ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  refine lintegral_congr_ae (h0.mono fun v hv ↦ ?_)
  beta_reduce
  rw [lintegral_inv_indicator_sphericalShell hv]

theorem lintegral_le_of_rayIntegral_le (hd : 1 ≤ Module.finrank ℝ V) {f g : V → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ u : V, u ≠ 0 → rayIntegral f u ≤ rayIntegral g u) : ∫⁻ v, f v ≤ ∫⁻ v, g v := by
  have hl : ENNReal.ofReal (log 2) ≠ 0 := (ENNReal.ofReal_pos.2 (log_pos one_lt_two)).ne'
  refine ennreal_cancel hl ENNReal.ofReal_ne_top ?_
  rw [lintegral_mul_log_two hd hf, lintegral_mul_log_two hd hg]
  refine lintegral_mono fun u ↦ ?_
  by_cases hu : u ∈ sphericalShell
  · rw [indicator_of_mem hu, indicator_of_mem hu]
    refine h u ?_
    rintro rfl
    have h' : (1 : ℝ) < ‖(0 : V)‖ := hu.1
    rw [norm_zero] at h'
    linarith
  · rw [indicator_of_notMem hu, indicator_of_notMem hu]

omit [FiniteDimensional ℝ V] in
theorem rayIntegral_const_mul (c : ℝ≥0∞) {g : V → ℝ≥0∞} (hg : Measurable g) (u : V) :
    rayIntegral (fun v ↦ c * g v) u = c * rayIntegral g u := by
  rw [rayIntegral, rayIntegral, ← lintegral_const_mul]
  · refine lintegral_congr fun ρ ↦ ?_
    ring
  · exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (hg.comp (measurable_id.smul_const u))

theorem lintegral_le_mul_of_rayIntegral_le (hd : 1 ≤ Module.finrank ℝ V) {f g : V → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (c : ℝ≥0∞)
    (h : ∀ u : V, u ≠ 0 → rayIntegral f u ≤ c * rayIntegral g u) :
    ∫⁻ v, f v ≤ c * ∫⁻ v, g v := by
  rw [← lintegral_const_mul _ hg]
  refine lintegral_le_of_rayIntegral_le hd hf (measurable_const.mul hg) fun u hu ↦ ?_
  rw [rayIntegral_const_mul c hg u]
  exact h u hu

theorem mul_le_lintegral_of_le_rayIntegral (hd : 1 ≤ Module.finrank ℝ V) {f g : V → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (c : ℝ≥0∞)
    (h : ∀ u : V, u ≠ 0 → c * rayIntegral g u ≤ rayIntegral f u) :
    c * ∫⁻ v, g v ≤ ∫⁻ v, f v := by
  rw [← lintegral_const_mul _ hg]
  refine lintegral_le_of_rayIntegral_le hd (measurable_const.mul hg) hf fun u hu ↦ ?_
  rw [rayIntegral_const_mul c hg u]
  exact h u hu

omit [FiniteDimensional ℝ V] in
theorem rayIntegral_smul (hd : 1 ≤ Module.finrank ℝ V) {f : V → ℝ≥0∞} (hf : Measurable f)
    (u : V) {m : ℝ} (hm : 0 < m) :
    rayIntegral f (m • u) = ENNReal.ofReal (m ^ Module.finrank ℝ V)⁻¹ * rayIntegral f u := by
  obtain ⟨d, hdV⟩ : ∃ d, Module.finrank ℝ V = d := ⟨_, rfl⟩
  have hd' : 1 ≤ d := hdV ▸ hd
  simp only [rayIntegral, hdV]
  set H : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator fun s ↦ ENNReal.ofReal (s ^ (d - 1)) * f (s • u)
    with hH
  have hHm : Measurable H := ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
    (hf.comp (measurable_id.smul_const u))).indicator measurableSet_Ioi
  have e1 : ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) * f (ρ • m • u) =
      ∫⁻ ρ, ENNReal.ofReal (m ^ (d - 1))⁻¹ * H (ρ * m) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun ρ ↦ ?_
    by_cases hρ : ρ ∈ Ioi (0 : ℝ)
    · have hρ' : (0 : ℝ) < ρ := hρ
      have hρm : ρ * m ∈ Ioi (0 : ℝ) := mul_pos hρ' hm
      have hm' := hm.ne'
      rw [indicator_of_mem hρ, hH, indicator_of_mem hρm, smul_smul, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_pow]
      field_simp
    · have hρm : ρ * m ∉ Ioi (0 : ℝ) := fun h ↦ hρ (pos_of_mul_pos_left h hm.le)
      rw [indicator_of_notMem hρ, hH, indicator_of_notMem hρm, mul_zero]
  have e2 : ∫⁻ ρ, H (ρ * m) = ENNReal.ofReal m⁻¹ * ∫⁻ s, H s := by
    rw [← lintegral_map hHm (measurable_mul_const m), Real.map_volume_mul_right hm.ne',
      lintegral_smul_measure, abs_of_pos (inv_pos.2 hm), smul_eq_mul]
  rw [e1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e2, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), hH, lintegral_indicator measurableSet_Ioi]
  congr 2
  have e : m ^ d = m ^ (d - 1) * m := by rw [← pow_succ, Nat.sub_add_cancel hd']
  rw [e, mul_inv]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem rayIntegral_indicator_le_one (hd : 1 ≤ Module.finrank ℝ V) {h : V → ℝ}
    (hhom : ∀ ρ : ℝ, 0 < ρ → ∀ v, h (ρ • v) = ρ * h v) {u : V} (hu : 0 < h u) :
    rayIntegral ({v | h v ≤ 1}.indicator 1) u =
      ENNReal.ofReal ((1 / h u) ^ Module.finrank ℝ V / Module.finrank ℝ V) := by
  set d := Module.finrank ℝ V
  have e : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) * {v | h v ≤ 1}.indicator 1 (ρ • u) =
      (Iic (1 / h u)).indicator (fun ρ ↦ ENNReal.ofReal (ρ ^ (d - 1))) ρ := by
    intro ρ hρ
    have hiff : ρ • u ∈ {v | h v ≤ 1} ↔ ρ ∈ Iic (1 / h u) := by
      simp only [mem_ofPred_eq, mem_Iic, hhom ρ hρ u]
      rw [le_div_iff₀ hu]
    by_cases hm : ρ ∈ Iic (1 / h u)
    · rw [indicator_of_mem hm, indicator_of_mem (hiff.2 hm), Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hm, indicator_of_notMem (mt hiff.1 hm), mul_zero]
  have hint : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (d - 1)) (Ioc 0 (1 / h u)) :=
    (continuous_pow _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [rayIntegral, setLIntegral_congr_fun measurableSet_Ioi e,
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun ρ hρ ↦ pow_nonneg hρ.1.le _),
    ← intervalIntegral.integral_of_le (by positivity), integral_pow]
  have hd' : ((d - 1 : ℕ) : ℝ) + 1 = d := by
    rw [Nat.cast_sub hd]
    push_cast
    ring
  rw [Nat.sub_add_cancel hd, hd', zero_pow (show d ≠ 0 by omega), sub_zero]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem rayIntegral_one_sub (hd : 1 ≤ Module.finrank ℝ V) {h : V → ℝ}
    (hhom : ∀ ρ : ℝ, 0 < ρ → ∀ v, h (ρ • v) = ρ * h v) {u : V} (hu : 0 < h u) :
    rayIntegral (fun v ↦ ENNReal.ofReal (max (1 - h v) 0)) u =
      ENNReal.ofReal ((1 / h u) ^ Module.finrank ℝ V /
        (Module.finrank ℝ V * (Module.finrank ℝ V + 1))) := by
  set d := Module.finrank ℝ V
  set c := 1 / h u with hc
  have e : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
      ENNReal.ofReal (max (1 - h (ρ • u)) 0) =
      (Iic c).indicator (fun ρ ↦ ENNReal.ofReal (ρ ^ (d - 1) - h u * ρ ^ d)) ρ := by
    intro ρ hρ
    have hρ' : (0 : ℝ) < ρ := hρ
    rw [hhom ρ hρ' u, ← ENNReal.ofReal_mul (by positivity)]
    by_cases hm : ρ ∈ Iic c
    · rw [indicator_of_mem hm]
      have h1 : ρ * h u ≤ 1 := by
        have := (le_div_iff₀ hu).1 (show ρ ≤ 1 / h u from hm)
        exact this
      rw [max_eq_left (by linarith)]
      congr 1
      have e : ρ ^ d = ρ ^ (d - 1) * ρ := by rw [← pow_succ, Nat.sub_add_cancel hd]
      rw [e]
      ring
    · rw [indicator_of_notMem hm]
      have h1 : 1 < ρ * h u := by
        have : 1 / h u < ρ := not_le.1 hm
        rwa [div_lt_iff₀ hu] at this
      rw [max_eq_right (by linarith), mul_zero, ENNReal.ofReal_zero]
  have hint : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (d - 1) - h u * ρ ^ d) (Ioc 0 c) :=
    (by fun_prop : Continuous fun ρ : ℝ ↦ ρ ^ (d - 1) - h u * ρ ^ d).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hnn : ∀ᵐ ρ ∂(volume.restrict (Ioc 0 c)), 0 ≤ ρ ^ (d - 1) - h u * ρ ^ d := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun ρ hρ ↦ ?_
    have h1 : ρ * h u ≤ 1 := (le_div_iff₀ hu).1 hρ.2
    have e : ρ ^ d = ρ ^ (d - 1) * ρ := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [e]
    have := pow_nonneg hρ.1.le (d - 1)
    nlinarith
  rw [rayIntegral, setLIntegral_congr_fun measurableSet_Ioi e,
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · have hd' : ((d - 1 : ℕ) : ℝ) + 1 = d := by
      rw [Nat.cast_sub hd]
      push_cast
      ring
    rw [Nat.sub_add_cancel hd, hd', zero_pow (show d ≠ 0 by omega),
      zero_pow (show d + 1 ≠ 0 by omega), sub_zero, sub_zero]
    congr 1
    have hq : h u * c = 1 := by rw [hc, mul_one_div_cancel hu.ne']
    have hd0 : (d : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have e : h u * (c ^ (d + 1) / ((d : ℝ) + 1)) = c ^ d / ((d : ℝ) + 1) := by
      rw [pow_succ, show h u * (c ^ d * c / ((d : ℝ) + 1)) =
        c ^ d * (h u * c) / ((d : ℝ) + 1) by ring, hq, mul_one]
    rw [e]
    field_simp
    ring
  · exact (continuous_pow _).intervalIntegrable _ _
  · exact ((continuous_pow _).const_mul _).intervalIntegrable _ _

end B0121
