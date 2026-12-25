module

public import SelbergOrthogonality.DensityUpper.Slice
public import SelbergOrthogonality.DensityUpper.PieceBound

@[expose] public section

noncomputable section
open Real Filter Set Metric MeasureTheory
open scoped ENNReal
namespace Selberg

theorem Continuation.count_bound {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (he : GlobalEuler a) {μ : Coeff} (hμ : a * μ = 1)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hdisc : ∀ t : ℝ, ((∑ᶠ w, MeromorphicOn.divisor g (closedBall ((2 : ℂ) + t * Complex.I) 2) w : ℤ) : ℝ) ≤
      K₀ * Real.log (4 + |t|))
    {Cμ : ℝ} (hCμ : 0 ≤ Cμ) (hμlin : ∀ n : ℕ, ‖μ n‖ ≤ Cμ * n)
    {Cg : ℝ} {kg : ℕ} (hCg : 0 ≤ Cg)
    (hpoly : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → ‖g z‖ ≤ Cg * (1 + |z.im|) ^ kg)
    {σ u T X Y MB δ Ibd B₂ : ℝ} {J : ℕ}
    (hu : 1 / 2 < u) (huσ : u < σ) (hσ : σ ≤ 1) (hT : 4 ≤ T) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hJ : 1 ≤ J) (hXJ : 6 * X * Y ≤ X * 2 ^ J) (hδ : 0 < δ) (hMB : Cμ * (X + 1) ^ 2 ≤ MB)
    (hMB0 : 0 < MB) (hB₂ : 0 ≤ B₂)
    (hI : ∀ v : ℝ, u ≤ v → v ≤ 2 →
      ∫ t in (T / 2)..(4 * T), ‖value m g (line v t) - LSeries ⇑(cutoff a Y) (line v t)‖ ^ 2 ≤ Ibd)
    (hB : ∀ v : ℝ, u ≤ v → v ≤ 2 → ∀ j ∈ Finset.range J,
      volume {t : ℝ | t ∈ Icc (T / 2) (4 * T) ∧
        (4 * J / Real.exp (-δ))⁻¹ < ‖LSeries ⇑(piece (merr a μ X Y) X j) (line v t)‖} ≤
        ENNReal.ofReal B₂) :
    zeroCount g σ T ≤ K₀ * Real.log (4 + 4 * T) *
      ((2 - u) * (Ibd / (Real.exp (-δ) / (2 * MB)) ^ 2 + J * B₂)) /
      (π * ((σ - u) / 2) ^ 2 * δ / (Real.log (Cg * (1 + 4 * T) ^ kg * MB + 1) + δ)) := by
  have hT0 : 0 < T := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hY0 : 0 < Y := by linarith
  have he0 : 0 < Real.exp (-δ) := Real.exp_pos _
  set Mz : ℂ → ℂ := LSeries ⇑(trunc μ X) with hMzdef
  set R : ℂ → ℂ := fun z => value m g z * Mz z - 1 with hRdef
  have hMzd : Differentiable ℂ Mz := lseries_differentiable (trunc_support μ X)
  have hMzb : ∀ z : ℂ, 0 ≤ z.re → ‖Mz z‖ ≤ MB := fun z hz =>
    (trunc_lseries_le hCμ hX0 hμlin hz).trans hMB
  have hIbd : 0 ≤ Ibd := le_trans (intervalIntegral.integral_nonneg (by linarith)
    fun t _ => by positivity) (hI u le_rfl (by linarith))
  have hsmall : ∀ n : ℕ, (n : ℝ) ≤ X → merr a μ X Y n = 0 := merr_small hμ hXY hY0
  have hlarge : ∀ n : ℕ, X * 2 ^ J < (n : ℝ) → merr a μ X Y n = 0 := by
    intro n hn
    apply merr_large a μ hX hY0 n
    have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    have h3 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
    have h4 : ((⌊2 * Y⌋₊ : ℝ) + 1) * ((⌊X⌋₊ : ℝ) + 1) ≤ (2 * Y + 1) * (X + 1) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h5 : (((⌊2 * Y⌋₊ + 1) * (⌊X⌋₊ + 1) : ℕ) : ℝ) < (n : ℝ) := by
      push_cast
      nlinarith
    exact (Nat.cast_lt.mp h5).le
  have hdec : ∀ z : ℂ, LSeries ⇑(cutoff a Y) z * Mz z - 1 =
      ∑ j ∈ Finset.range J, LSeries ⇑(piece (merr a μ X Y) X j) z := by
    intro z
    rw [← lseries_merr a μ X hY0, lseries_piece_sum hX0 hsmall hlarge]
  have hRm : Measurable R := by
    have h1 : Measurable (value m g) := by
      unfold value
      exact h.entire.continuous.measurable.div
        ((continuous_id.sub continuous_const).pow m).measurable
    exact (h1.mul hMzd.continuous.measurable).sub measurable_const
  set E := {z : ℂ | u ≤ z.re ∧ z.re ≤ 2 ∧ T / 2 < z.im ∧ z.im ≤ 4 * T ∧
      Real.exp (-δ) < ‖R z‖} with hEdef
  have hEm : MeasurableSet E := by
    have e : E = {z : ℂ | u ≤ z.re} ∩ {z : ℂ | z.re ≤ 2} ∩ {z : ℂ | T / 2 < z.im} ∩
        {z : ℂ | z.im ≤ 4 * T} ∩ {z : ℂ | Real.exp (-δ) < ‖R z‖} := by
      ext z
      simp only [hEdef, mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [e]
    refine ((((measurableSet_le measurable_const Complex.measurable_re).inter
      (measurableSet_le Complex.measurable_re measurable_const)).inter
      (measurableSet_lt measurable_const Complex.measurable_im)).inter
      (measurableSet_le Complex.measurable_im measurable_const)).inter
      (measurableSet_lt measurable_const hRm.norm)
  have hslice : ∀ x ∈ Icc u 2, volume {t : ℝ | line x t ∈ E} ≤
      ENNReal.ofReal (Ibd / (Real.exp (-δ) / (2 * MB)) ^ 2 + J * B₂) := by
    intro x hx
    have hset : {t : ℝ | line x t ∈ E} = {t : ℝ | t ∈ Ioc (T / 2) (4 * T) ∧
        Real.exp (-δ) < ‖value m g (line x t) * Mz (line x t) - 1‖} := by
      ext t
      simp only [hEdef, hRdef, Set.mem_ofPred_eq, line_re, line_im, mem_Ioc]
      constructor
      · rintro ⟨_, _, h3, h4, h5⟩
        exact ⟨⟨h3, h4⟩, h5⟩
      · rintro ⟨⟨h3, h4⟩, h5⟩
        exact ⟨hx.1, hx.2, h3, h4, h5⟩
    rw [hset]
    have hl : Continuous fun t : ℝ => line x t := by unfold line; fun_prop
    have hcont : ContinuousOn (fun t : ℝ => ‖value m g (line x t) -
        LSeries ⇑(cutoff a Y) (line x t)‖ ^ 2) (Icc (T / 2) (4 * T)) :=
      ((value_line_continuousOn h.entire x hT0).sub
        ((lseries_cutoff_continuous a hY0).comp hl).continuousOn).norm.pow 2
    exact slice_measure (F := value m g) (A := LSeries ⇑(cutoff a Y)) (Mz := Mz)
      (P := fun j => LSeries ⇑(piece (merr a μ X Y) X j)) hJ he0 hMB0 hT0 hB₂
      (fun t => hMzb _ (by rw [line_re]; linarith [hx.1]))
      (fun t => hdec _) hcont (hI x hx.1 hx.2) (hB x hx.1 hx.2)
  have hV0 : 0 ≤ Ibd / (Real.exp (-δ) / (2 * MB)) ^ 2 + J * B₂ := by positivity
  have hvol := volume_le_of_slices (u := u) (w := 2) hEm hV0
    (fun z hz => ⟨hz.1, hz.2.1⟩) hslice
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have han : AnalyticOnNhd ℂ R {z : ℂ | 0 < z.im} := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h1
      rw [h1] at hz
      simp at hz
    exact (((value_differentiableAt h.entire m hz1).mul (hMzd z)).sub_const 1).differentiableWithinAt
  have h1 : ∀ ρ, g ρ = 0 → 1 ≤ ‖R ρ‖ := by
    intro ρ hρ
    simp [hRdef, value, hρ]
  have hL0 : 0 ≤ Real.log (Cg * (1 + 4 * T) ^ kg * MB + 1) :=
    Real.log_nonneg (by
      have h14 : 0 ≤ 1 + 4 * T := by linarith
      have : 0 ≤ Cg * (1 + 4 * T) ^ kg * MB := by positivity
      linarith)
  have hb : ∀ z : ℂ, u ≤ z.re → z.re ≤ 2 → T / 2 < z.im → z.im ≤ 4 * T →
      ‖R z‖ ≤ Real.exp (Real.log (Cg * (1 + 4 * T) ^ kg * MB + 1)) := by
    intro z h1 h2 h3 h4
    have h14 : 0 ≤ 1 + 4 * T := by linarith
    have hpos : 0 ≤ Cg * (1 + 4 * T) ^ kg * MB := by positivity
    rw [Real.exp_log (by linarith)]
    have him : 1 ≤ z.im := by linarith
    have hg := hpoly z (by linarith) h2
    have habs : |z.im| ≤ 4 * T := by rw [abs_of_pos (by linarith)]; exact h4
    have hpow : (1 + |z.im|) ^ kg ≤ (1 + 4 * T) ^ kg :=
      pow_le_pow_left₀ (by positivity) (by linarith) kg
    calc ‖R z‖ ≤ ‖value m g z * Mz z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖value m g z‖ * ‖Mz z‖ + 1 := by rw [norm_mul, norm_one]
      _ ≤ (Cg * (1 + 4 * T) ^ kg) * MB + 1 := by
          gcongr
          · exact (value_norm_le (one_le_norm_sub_one_of_im him)).trans
              (hg.trans (mul_le_mul_of_nonneg_left hpow hCg))
          · exact hMzb z (by linarith)
  have hr : 0 < (σ - u) / 2 := by linarith
  have hu2 : 0 ≤ 2 - u := by linarith
  have hV : 0 ≤ (2 - u) * (Ibd / (Real.exp (-δ) / (2 * MB)) ^ 2 + J * B₂) := mul_nonneg hu2 hV0
  exact count_detect h.entire hK₀ hdisc (fun s hs => h.ne_zero_right he hs) hr
    (by linarith) (by linarith) hT hδ hL0 hV han h1 hb hvol

end Selberg
