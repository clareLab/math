module

public import SelbergOrthogonality.Recovery.MainTermVertical

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate Topology

namespace Selberg

theorem integrable_one_add_abs_rpow {e : ℝ} (he : e < -1) :
    Integrable (fun t : ℝ => (1 + |t|) ^ e) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := -e) (by simp; linarith)
  simpa [Real.norm_eq_abs] using h

theorem MainTermGamma.h_pos {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) : 0 < h := by
  linarith [hG.h_gt]

theorem mainM_differentiableOn {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) (τ ς : ℝ) :
    DifferentiableOn ℂ (mainM G h κ τ (fun _ => 1) (signB ς)) ({s | 0 < s.re} ∩ mainStrip) := by
  intro s hs
  exact ((mainH_differentiableAt h κ τ ς hs.2).differentiableWithinAt).div
    (hG.diff s hs.1 |>.mono inter_subset_left) (hG.ne_zero s hs.1)

theorem mainM_line_continuous {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) (τ ς : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 7 / 5) :
    Continuous fun t : ℝ => mainM G h κ τ (fun _ => 1) (signB ς) (line σ t) := by
  refine (mainM_differentiableOn hG τ ς).continuousOn.comp_continuous (continuous_line σ) fun t => ?_
  exact ⟨by simpa using hσ, line_mem_mainStrip ⟨by linarith, hσ'⟩ t⟩

theorem mainM_conj {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) (τ ς : ℝ) {s : ℂ}
    (hs : 0 < s.re) (hs' : s ∈ mainStrip) :
    mainM G h κ τ (fun _ => 1) (signB ς) (conj s) = conj (mainM G h κ τ (fun _ => 1) (signB ς) s) := by
  unfold mainM
  rw [mainH_conj hs', hG.conj_symm s hs, map_div₀]

theorem mainM_bound {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) (τ ς : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 7 / 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a b, ∀ t : ℝ,
      ‖mainM G h κ τ (fun _ => 1) (signB ς) (line σ t)‖ ≤ C * (1 + |t|) ^ (h - mainNu h τ - h * σ) := by
  obtain ⟨CH, hCH, hH⟩ := mainH_norm_upper h κ τ ς hG.h_pos
  obtain ⟨c0, C0, hc0, hC0, hGb⟩ := hG.bounds ha hab (by linarith)
  refine ⟨CH / c0, div_pos hCH hc0, fun σ hσ t => ?_⟩
  have hσ' : σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have h1 := hH σ hσ' t
  have h2 := (hGb σ hσ t).1
  have hX : 0 < 1 + |t| := by positivity
  have hE : 0 < Real.exp (-(π * h * |t| / 2)) := Real.exp_pos _
  have hP : 0 < c0 * ((1 + |t|) ^ (h * σ + κ) * Real.exp (-(π * h * |t| / 2))) := by positivity
  have hGpos : 0 < ‖G (line σ t)‖ := hP.trans_le h2
  unfold mainM
  rw [norm_div, div_le_iff₀ hGpos]
  calc ‖mainH h κ τ (fun _ => 1) (signB ς) (line σ t)‖
      ≤ CH * (1 + |t|) ^ (h + κ - mainNu h τ) * Real.exp (-(π * h * |t| / 2)) := h1
    _ = CH / c0 * (1 + |t|) ^ (h - mainNu h τ - h * σ) *
          (c0 * ((1 + |t|) ^ (h * σ + κ) * Real.exp (-(π * h * |t| / 2)))) := by
        rw [show h + κ - mainNu h τ = (h - mainNu h τ - h * σ) + (h * σ + κ) by ring,
          Real.rpow_add hX (h - mainNu h τ - h * σ) (h * σ + κ)]
        field_simp
    _ ≤ _ := by gcongr

theorem mainM_lower {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) (τ : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 7 / 5) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ Icc a b, ∀ t : ℝ,
      c * (1 + |t|) ^ (h - mainNu h τ - h * σ) ≤ ‖mainM G h κ τ (fun _ => 1) (signB 1) (line σ t)‖ := by
  obtain ⟨cH, hcH, hH⟩ := mainH_norm_lower h κ τ hG.h_pos
  obtain ⟨c0, C0, hc0, hC0, hGb⟩ := hG.bounds ha hab (by linarith)
  refine ⟨cH / C0, div_pos hcH hC0, fun σ hσ t => ?_⟩
  have hσ' : σ ∈ Icc (-(2 / 5) : ℝ) (7 / 5) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have h1 := hH σ hσ' t
  have h2 := (hGb σ hσ t).2
  have h3 := (hGb σ hσ t).1
  have hX : 0 < 1 + |t| := by positivity
  have hP : 0 < c0 * ((1 + |t|) ^ (h * σ + κ) * Real.exp (-(π * h * |t| / 2))) := by positivity
  have hGpos : 0 < ‖G (line σ t)‖ := hP.trans_le h3
  unfold mainM
  rw [norm_div, le_div_iff₀ hGpos]
  calc cH / C0 * (1 + |t|) ^ (h - mainNu h τ - h * σ) * ‖G (line σ t)‖
      ≤ cH / C0 * (1 + |t|) ^ (h - mainNu h τ - h * σ) *
          (C0 * ((1 + |t|) ^ (h * σ + κ) * Real.exp (-(π * h * |t| / 2)))) := by gcongr
    _ = cH * (1 + |t|) ^ (h + κ - mainNu h τ) * Real.exp (-(π * h * |t| / 2)) := by
        rw [show h + κ - mainNu h τ = (h - mainNu h τ - h * σ) + (h * σ + κ) by ring,
          Real.rpow_add hX (h - mainNu h τ - h * σ) (h * σ + κ)]
        field_simp
    _ ≤ _ := h1

theorem mainM_integrable {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ : ℝ}
    (hτ : 0 ≤ τ) (ς : ℝ) :
    Integrable fun t : ℝ => mainM G h κ τ (fun _ => 1) (signB ς) (line (7 / 5) t) := by
  obtain ⟨C, hC, hb⟩ := mainM_bound hG τ ς (a := 7 / 5) (b := 7 / 5) (by norm_num) le_rfl le_rfl
  have he : h - mainNu h τ - h * (7 / 5) < -1 := by
    unfold mainNu; have := hG.h_gt; nlinarith
  refine ((integrable_one_add_abs_rpow he).const_mul C).mono'
    (mainM_line_continuous hG τ ς (by norm_num) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun t => hb (7 / 5) ⟨le_rfl, le_rfl⟩ t)

theorem mainWc_eq (G : ℂ → ℂ) (h κ τ : ℝ) (W B : ℂ → ℂ) (x : ℝ) :
    mainWc G h κ τ W B x =
      (1 / (2 * π)) * ∫ t : ℝ, mainM G h κ τ W B (line (7 / 5) t) * (x : ℂ) ^ (line (7 / 5) t - 1) :=
  rfl

theorem mainWc_conj {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) (τ ς : ℝ) {x : ℝ}
    (hx : 0 < x) : conj (mainWc G h κ τ (fun _ => 1) (signB ς) x) =
      mainWc G h κ τ (fun _ => 1) (signB ς) x := by
  set f : ℝ → ℂ := fun t =>
    mainM G h κ τ (fun _ => 1) (signB ς) (line (7 / 5) t) * (x : ℂ) ^ (line (7 / 5) t - 1) with hf
  have hneg (t : ℝ) : f (-t) = conj (f t) := by
    have hs : 0 < (line (7 / 5) t).re := by simp only [line_re]; norm_num
    have hx' : (x : ℂ).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg hx.le]; exact pi_pos.ne
    simp only [hf, map_mul]
    rw [← mainM_conj hG τ ς hs (line_mem_mainStrip ⟨by norm_num, le_rfl⟩ t), conj_line]
    congr 1
    rw [show line (7 / 5) (-t) - 1 = conj (line (7 / 5) t - 1) by rw [map_sub, conj_line, map_one],
      Complex.cpow_conj _ _ hx', Complex.conj_ofReal]
  have hint : (∫ t : ℝ, f t) = conj (∫ t : ℝ, f t) := by
    rw [← integral_conj, ← integral_neg_eq_self]
    simp only [hneg]
  rw [mainWc_eq, map_mul, ← hf, ← hint]
  congr 1
  rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]

theorem mainW_ofReal {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) (τ ς : ℝ) {x : ℝ}
    (hx : 0 < x) : (mainW G h κ τ ς x : ℂ) = mainWc G h κ τ (fun _ => 1) (signB ς) x :=
  Complex.conj_eq_iff_re.mp (mainWc_conj hG τ ς hx)

theorem mainWc_continuousOn {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ : ℝ}
    (hτ : 0 ≤ τ) (ς : ℝ) : ContinuousOn (mainWc G h κ τ (fun _ => 1) (signB ς)) (Ioi 0) := by
  have h := vertical_continuousOn (σ := 7 / 5) (mainM_integrable hG hτ ς)
  exact continuousOn_const.mul h

theorem mainterm_continuous {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ : ℝ}
    (hτ : 0 ≤ τ) (ς : ℝ) : ContinuousOn (mainW G h κ τ ς) (Ioi 0) :=
  Complex.continuous_re.comp_continuousOn (mainWc_continuousOn hG hτ ς)

theorem mainterm_small (G : ℂ → ℂ) (h κ τ ς : ℝ) : ∃ C : ℝ, ∀ x : ℝ, 0 < x → |mainW G h κ τ ς x| ≤ C * x ^ (2 / 5 : ℝ) := by
  refine ⟨1 / (2 * π) * ∫ t : ℝ, ‖mainM G h κ τ (fun _ => 1) (signB ς) (line (7 / 5) t)‖,
    fun x hx => ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [mainWc_eq, norm_mul]
  have h1 := vertical_norm_le (σ := 7 / 5) hx
    (fun t => mainM G h κ τ (fun _ => 1) (signB ς) (line (7 / 5) t))
  have h2 : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [h2, show (7 / 5 : ℝ) - 1 = 2 / 5 by norm_num] at *
  calc 1 / (2 * π) * ‖∫ t : ℝ, mainM G h κ τ (fun _ => 1) (signB ς) (line (7 / 5) t) *
        (x : ℂ) ^ (line (7 / 5) t - 1)‖
      ≤ 1 / (2 * π) * (x ^ (2 / 5 : ℝ) *
          ∫ t : ℝ, ‖mainM G h κ τ (fun _ => 1) (signB ς) (line (7 / 5) t)‖) := by gcongr
    _ = _ := by ring

end Selberg
