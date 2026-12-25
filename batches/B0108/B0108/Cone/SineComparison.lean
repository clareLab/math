module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Real Set Filter Topology

namespace B0108

noncomputable section

theorem mul_cos_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : x * cos x ≤ sin x := by
  rcases lt_or_ge x (π / 2) with hx | hx
  · rcases eq_or_lt_of_le h0 with rfl | hpos
    · simp
    · have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx⟩
      have ht := lt_tan hpos hx
      rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
      exact ht.le
  · have hc : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hx (by linarith [pi_pos])
    have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi h0 h1
    nlinarith

theorem hasDerivAt_cos_min_pi (s : ℝ) :
    HasDerivAt (fun s => cos (min π s)) (-sin (min π s)) s := by
  rcases lt_trichotomy s π with h | h | h
  · have heq : (fun s => cos (min π s)) =ᶠ[𝓝 s] cos := by
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [min_eq_right (le_of_lt hx)]
    rw [min_eq_right h.le]
    exact (hasDerivAt_cos s).congr_of_eventuallyEq heq
  · subst h
    rw [min_self, sin_pi, neg_zero]
    have h1 : HasDerivWithinAt (fun s => cos (min π s)) 0 (Iic π) π := by
      have h := (hasDerivAt_cos π).hasDerivWithinAt (s := Iic π)
      rw [sin_pi, neg_zero] at h
      exact h.congr (fun x hx => by rw [min_eq_right (show x ≤ π from hx)]) (by rw [min_self])
    have h2 : HasDerivWithinAt (fun s => cos (min π s)) 0 (Ici π) π := by
      have h := (hasDerivAt_const π (-1 : ℝ)).hasDerivWithinAt (s := Ici π)
      exact h.congr (fun x hx => by rw [min_eq_left (show π ≤ x from hx), cos_pi])
        (by rw [min_self, cos_pi])
    have h3 := h1.union h2
    rw [Iic_union_Ici] at h3
    exact hasDerivWithinAt_univ.1 h3
  · have heq : (fun s => cos (min π s)) =ᶠ[𝓝 s] fun _ => -1 := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      rw [min_eq_left (le_of_lt hx), cos_pi]
    rw [min_eq_left h.le, sin_pi, neg_zero]
    exact (hasDerivAt_const s (-1 : ℝ)).congr_of_eventuallyEq heq

theorem antitoneOn_of_hasDerivAt_nonpos_off_finset {f f' : ℝ → ℝ} {p₀ q₀ : ℝ} (E : Finset ℝ)
    (hc : ContinuousOn f (Icc p₀ q₀)) (hd : ∀ x ∈ Ioo p₀ q₀, x ∉ E → HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Ioo p₀ q₀, x ∉ E → f' x ≤ 0) : AntitoneOn f (Icc p₀ q₀) := by
  have hnone : ∀ p q, p₀ ≤ p → p ≤ q → q ≤ q₀ → (∀ x ∈ Ioo p q, x ∉ E) → f q ≤ f p := by
    intro p q hp hpq hq hE
    have hsub : Ioo p q ⊆ Ioo p₀ q₀ := Ioo_subset_Ioo hp hq
    have hanti : AntitoneOn f (Icc p q) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc p q) (hc.mono (Icc_subset_Icc hp hq)) ?_ ?_
      · rw [interior_Icc]
        intro x hx
        exact (hd x (hsub hx) (hE x hx)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hd x (hsub hx) (hE x hx)).deriv]
        exact hn x (hsub hx) (hE x hx)
    exact hanti ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  have key : ∀ n : ℕ, ∀ p q, p₀ ≤ p → p ≤ q → q ≤ q₀ →
      (E.filter fun e => p < e ∧ e < q).card ≤ n → f q ≤ f p := by
    intro n
    induction n with
    | zero =>
      intro p q hp hpq hq hcard
      refine hnone p q hp hpq hq fun x hx hxE => ?_
      have hmem : x ∈ E.filter fun e => p < e ∧ e < q := Finset.mem_filter.2 ⟨hxE, hx.1, hx.2⟩
      have := Finset.card_pos.2 ⟨x, hmem⟩
      omega
    | succ n ih =>
      intro p q hp hpq hq hcard
      by_cases hex : ∃ e ∈ E, p < e ∧ e < q
      · obtain ⟨e, heE, hpe, heq⟩ := hex
        have heF : e ∈ E.filter fun x => p < x ∧ x < q := Finset.mem_filter.2 ⟨heE, hpe, heq⟩
        have hc1 : (E.filter fun x => p < x ∧ x < e).card ≤ n := by
          have hs : (E.filter fun x => p < x ∧ x < e) ⊆ (E.filter fun x => p < x ∧ x < q).erase e :=
            fun x hx => by
              obtain ⟨hxE, h1, h2⟩ := Finset.mem_filter.1 hx
              exact Finset.mem_erase.2 ⟨h2.ne, Finset.mem_filter.2 ⟨hxE, h1, h2.trans heq⟩⟩
          have := Finset.card_le_card hs
          rw [Finset.card_erase_of_mem heF] at this
          omega
        have hc2 : (E.filter fun x => e < x ∧ x < q).card ≤ n := by
          have hs : (E.filter fun x => e < x ∧ x < q) ⊆ (E.filter fun x => p < x ∧ x < q).erase e :=
            fun x hx => by
              obtain ⟨hxE, h1, h2⟩ := Finset.mem_filter.1 hx
              exact Finset.mem_erase.2 ⟨h1.ne', Finset.mem_filter.2 ⟨hxE, hpe.trans h1, h2⟩⟩
          have := Finset.card_le_card hs
          rw [Finset.card_erase_of_mem heF] at this
          omega
        exact (ih e q (hp.trans hpe.le) heq.le hq hc2).trans
          (ih p e hp hpe.le (heq.le.trans hq) hc1)
      · push Not at hex
        exact hnone p q hp hpq hq fun x hx hxE => absurd hx.2 (not_lt.2 (hex x hxE hx.1))
  intro p hp q hq hpq
  exact key _ p q hp.1 hpq hq.2 le_rfl

theorem sin_comparison_of_pos {a φ₀ q φ : ℝ} (ha : 0 < a) (haπ : a < π) (hq : 0 < q)
    (hφ0 : 0 ≤ φ) (hφa : φ ≤ a) :
    sin (a - φ) * cos (min π √((0 - φ₀) ^ 2 + q)) + sin φ * cos (min π √((a - φ₀) ^ 2 + q)) ≤
      sin a * cos (min π √((φ - φ₀) ^ 2 + q)) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = fun x => √((x - φ₀) ^ 2 + q) := ⟨_, rfl⟩
  have hρx : ∀ x, ρ x = √((x - φ₀) ^ 2 + q) := fun x => by rw [hρ]
  have hρpos : ∀ x, 0 < ρ x := fun x => by
    rw [hρx]; exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) hq)
  have hρsq : ∀ x, ρ x ^ 2 = (x - φ₀) ^ 2 + q := fun x => by
    rw [hρx]; exact Real.sq_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) hq).le
  have hρc : Continuous ρ := by
    rw [hρ]; exact Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).pow 2).add
      continuous_const)
  obtain ⟨dρ, hdρ⟩ : ∃ dρ : ℝ → ℝ, dρ = fun x => (x - φ₀) / ρ x := ⟨_, rfl⟩
  have hdρx : ∀ x, dρ x = (x - φ₀) / ρ x := fun x => by rw [hdρ]
  have hdρc : Continuous dρ := by
    rw [hdρ]; exact (continuous_id.sub continuous_const).div hρc fun x => (hρpos x).ne'
  have hρd : ∀ x, HasDerivAt ρ (dρ x) x := by
    intro x
    have h1 : HasDerivAt (fun x => (x - φ₀) ^ 2 + q) (2 * (x - φ₀)) x := by
      have h := (((hasDerivAt_id' x).sub_const φ₀).pow 2).add_const q
      convert h using 1
      norm_num
    have h2 := h1.sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) hq).ne'
    rw [hρ, hdρx, hρx]
    convert h2 using 1
    rw [mul_div_mul_left _ _ (two_ne_zero (α := ℝ))]
  have hdρd : ∀ x, HasDerivAt dρ (q / ρ x ^ 3) x := by
    intro x
    have h := ((hasDerivAt_id' x).sub_const φ₀).div (hρd x) (hρpos x).ne'
    rw [hdρ]
    convert h using 1
    have hp := (hρpos x).ne'
    rw [hdρx]
    calc q / ρ x ^ 3 = (1 * ρ x - (ρ x ^ 2 - q) / ρ x) / ρ x ^ 2 := by field_simp; ring
      _ = (1 * ρ x - (x - φ₀) * ((x - φ₀) / ρ x)) / ρ x ^ 2 := by
        rw [hρsq x]
        ring
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ, U = fun x => cos (min π (ρ x)) := ⟨_, rfl⟩
  have hUx : ∀ x, U x = cos (min π (ρ x)) := fun x => by rw [hU]
  have hUc : Continuous U := by
    rw [hU]; exact continuous_cos.comp (continuous_const.min hρc)
  obtain ⟨dU, hdU⟩ : ∃ dU : ℝ → ℝ, dU = fun x => -sin (min π (ρ x)) * dρ x := ⟨_, rfl⟩
  have hdUx : ∀ x, dU x = -sin (min π (ρ x)) * dρ x := fun x => by rw [hdU]
  have hdUc : Continuous dU := by
    rw [hdU]; exact ((continuous_sin.comp (continuous_const.min hρc)).neg).mul hdρc
  have hUd : ∀ x, HasDerivAt U (dU x) x := by
    intro x
    rw [hU, hdUx]
    exact (hasDerivAt_cos_min_pi (ρ x)).comp x (hρd x)
  obtain ⟨d2U, hd2U⟩ : ∃ d2U : ℝ → ℝ, d2U = fun x =>
      if ρ x < π then -(cos (ρ x) * dρ x) * dρ x + -sin (ρ x) * (q / ρ x ^ 3) else 0 :=
    ⟨_, rfl⟩
  have hdUd : ∀ x, ρ x ≠ π → HasDerivAt dU (d2U x) x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have heq : dU =ᶠ[𝓝 x] fun y => -sin (ρ y) * dρ y := by
        filter_upwards [hρc.continuousAt.eventually (Iio_mem_nhds hlt)] with y hy
        rw [hdUx, min_eq_right (le_of_lt hy)]
      have h := ((hρd x).sin.neg).mul (hdρd x)
      rw [hd2U]
      simp only [ite_eq_left hlt]
      exact h.congr_of_eventuallyEq heq
    · have heq : dU =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hρc.continuousAt.eventually (Ioi_mem_nhds hgt)] with y hy
        rw [hdUx, min_eq_left (le_of_lt hy), sin_pi, neg_zero, zero_mul]
      rw [hd2U]
      simp only [ite_eq_right (not_lt.2 hgt.le)]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  have hsec : ∀ x, ρ x ≠ π → d2U x + U x ≤ 0 := by
    intro x hx
    rw [hd2U, hUx]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp only [ite_eq_left hlt]
      rw [min_eq_right hlt.le]
      have hp := hρpos x
      have e1 : dρ x ^ 2 = 1 - q / ρ x ^ 2 := by
        rw [hdρx, div_pow, show (x - φ₀) ^ 2 = ρ x ^ 2 - q by linarith [hρsq x], sub_div,
          div_self (pow_ne_zero 2 hp.ne')]
      have key : -(cos (ρ x) * dρ x) * dρ x + -sin (ρ x) * (q / ρ x ^ 3) + cos (ρ x) =
          q / ρ x ^ 3 * (ρ x * cos (ρ x) - sin (ρ x)) := by
        have e2 : -(cos (ρ x) * dρ x) * dρ x = -cos (ρ x) * dρ x ^ 2 := by ring
        have hp' := hp.ne'
        rw [e2, e1]
        field_simp; ring
      rw [key]
      exact mul_nonpos_of_nonneg_of_nonpos (div_pos hq (pow_pos hp 3)).le
        (by linarith [mul_cos_le_sin hp.le hlt.le])
    · simp only [ite_eq_right (not_lt.2 hgt.le)]
      rw [min_eq_left hgt.le, cos_pi]
      norm_num
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => sin a * U x - sin (a - x) * U 0 - sin x * U a :=
    ⟨_, rfl⟩
  have hFx : ∀ x, F x = sin a * U x - sin (a - x) * U 0 - sin x * U a := fun x => by rw [hF]
  have hFc : Continuous F := by
    rw [hF]
    exact ((continuous_const.mul hUc).sub ((continuous_sin.comp (continuous_const.sub
      continuous_id)).mul continuous_const)).sub (continuous_sin.mul continuous_const)
  obtain ⟨dF, hdF⟩ : ∃ dF : ℝ → ℝ, dF = fun x => sin a * dU x + cos (a - x) * U 0 - cos x * U a :=
    ⟨_, rfl⟩
  have hdFx : ∀ x, dF x = sin a * dU x + cos (a - x) * U 0 - cos x * U a := fun x => by rw [hdF]
  have hdFc : Continuous dF := by
    rw [hdF]
    exact ((continuous_const.mul hdUc).add ((continuous_cos.comp (continuous_const.sub
      continuous_id)).mul continuous_const)).sub (continuous_cos.mul continuous_const)
  have hFd : ∀ x, HasDerivAt F (dF x) x := by
    intro x
    have h := (((hUd x).const_mul (sin a)).sub ((((hasDerivAt_id' x).const_sub a).sin).mul_const
      (U 0))).sub ((hasDerivAt_sin x).mul_const (U a))
    rw [hF, hdFx]
    convert h using 1
    ring
  have hdFd : ∀ x, ρ x ≠ π → HasDerivAt dF
      (sin a * d2U x + sin (a - x) * U 0 + sin x * U a) x := by
    intro x hx
    have h := (((hdUd x hx).const_mul (sin a)).add ((((hasDerivAt_id' x).const_sub a).cos).mul_const
      (U 0))).sub ((hasDerivAt_cos x).mul_const (U a))
    rw [hdF]
    convert h using 1
    ring
  set c : ℝ := (π - a) / 2 with hcdef
  have hψpos : ∀ x ∈ Icc 0 a, 0 < sin (x + c) := fun x hx =>
    sin_pos_of_pos_of_lt_pi (by rw [hcdef]; linarith [hx.1]) (by rw [hcdef]; linarith [hx.2])
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun x => sin (x + c) * dF x - cos (x + c) * F x := ⟨_, rfl⟩
  have hWx : ∀ x, W x = sin (x + c) * dF x - cos (x + c) * F x := fun x => by rw [hW]
  have hWc : Continuous W := by
    rw [hW]
    exact ((continuous_sin.comp (continuous_id.add continuous_const)).mul hdFc).sub
      ((continuous_cos.comp (continuous_id.add continuous_const)).mul hFc)
  have hWd : ∀ x, ρ x ≠ π → HasDerivAt W (sin (x + c) * sin a * (d2U x + U x)) x := by
    intro x hx
    have hs : HasDerivAt (fun y => sin (y + c)) (cos (x + c)) x := by
      have h := ((hasDerivAt_id' x).add_const c).sin
      simpa using h
    have hc' : HasDerivAt (fun y => cos (y + c)) (-sin (x + c)) x := by
      have h := ((hasDerivAt_id' x).add_const c).cos
      simpa using h
    have h := (hs.mul (hdFd x hx)).sub (hc'.mul (hFd x))
    rw [hW]
    convert h using 1
    rw [hFx, hdFx]
    ring
  set E : Finset ℝ := {φ₀ - √(π ^ 2 - q), φ₀ + √(π ^ 2 - q)} with hEdef
  have hE : ∀ x, x ∉ E → ρ x ≠ π := by
    intro x hxE hx
    apply hxE
    have h1 : (x - φ₀) ^ 2 = π ^ 2 - q := by
      have h0 := hρsq x
      rw [hx] at h0
      linarith
    have h2 : 0 ≤ π ^ 2 - q := by rw [← h1]; positivity
    have h3 : (x - φ₀) ^ 2 = √(π ^ 2 - q) ^ 2 := by rw [Real.sq_sqrt h2, h1]
    have h5 : (x - φ₀ - √(π ^ 2 - q)) * (x - φ₀ + √(π ^ 2 - q)) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.1 h5 with h4 | h4
    · rw [hEdef]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right
      linarith
    · rw [hEdef]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      left
      linarith
  have hWanti : AntitoneOn W (Icc 0 a) := by
    refine antitoneOn_of_hasDerivAt_nonpos_off_finset E hWc.continuousOn
      (fun x _ hxE => hWd x (hE x hxE)) fun x hx hxE => ?_
    have h1 := hψpos x (Ioo_subset_Icc_self hx)
    have h2 : 0 < sin a := sin_pos_of_pos_of_lt_pi ha haπ
    have h3 := hsec x (hE x hxE)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos h1 h2).le h3
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun x => F x / sin (x + c) := ⟨_, rfl⟩
  have hGd : ∀ x ∈ Icc 0 a, HasDerivAt G (W x / sin (x + c) ^ 2) x := by
    intro x hx
    have hs : HasDerivAt (fun y => sin (y + c)) (cos (x + c)) x := by
      have h := ((hasDerivAt_id' x).add_const c).sin
      simpa using h
    have h := (hFd x).div hs (hψpos x hx).ne'
    rw [hG]
    convert h using 1
    rw [hWx]
    ring
  have hGc : ContinuousOn G (Icc 0 a) := fun x hx => (hGd x hx).continuousAt.continuousWithinAt
  have hG0 : G 0 = 0 := by
    rw [hG]
    simp only
    rw [hFx, sub_zero, sin_zero]
    ring
  have hGa : G a = 0 := by
    rw [hG]
    simp only
    rw [hFx, sub_self, sin_zero]
    ring
  have hGφ : 0 ≤ G φ := by
    rcases le_or_gt 0 (W φ) with hWφ | hWφ
    · have hmono : MonotoneOn G (Icc 0 φ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 φ)
          (hGc.mono (Icc_subset_Icc le_rfl hφa)) ?_ ?_
        · rw [interior_Icc]
          intro x hx
          exact (hGd x ⟨hx.1.le, hx.2.le.trans hφa⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro x hx
          have hxI : x ∈ Icc 0 a := ⟨hx.1.le, hx.2.le.trans hφa⟩
          rw [(hGd x hxI).deriv]
          have hWle : W φ ≤ W x := hWanti hxI ⟨hφ0, hφa⟩ hx.2.le
          exact div_nonneg (hWφ.trans hWle) (sq_nonneg _)
      have h := hmono ⟨le_rfl, hφ0⟩ ⟨hφ0, le_rfl⟩ hφ0
      rwa [hG0] at h
    · have hanti : AntitoneOn G (Icc φ a) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc φ a)
          (hGc.mono (Icc_subset_Icc hφ0 le_rfl)) ?_ ?_
        · rw [interior_Icc]
          intro x hx
          exact (hGd x ⟨hφ0.trans hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro x hx
          have hxI : x ∈ Icc 0 a := ⟨hφ0.trans hx.1.le, hx.2.le⟩
          rw [(hGd x hxI).deriv]
          have hWle : W x ≤ W φ := hWanti ⟨hφ0, hφa⟩ hxI hx.1.le
          exact div_nonpos_of_nonpos_of_nonneg (hWle.trans hWφ.le) (sq_nonneg _)
      have h := hanti ⟨le_rfl, hφa⟩ ⟨hφa, le_rfl⟩ hφa
      rwa [hGa] at h
  have hFφ : 0 ≤ F φ := by
    have h := mul_nonneg hGφ (hψpos φ ⟨hφ0, hφa⟩).le
    rw [hG] at h
    simp only at h
    rwa [div_mul_cancel₀ _ (hψpos φ ⟨hφ0, hφa⟩).ne'] at h
  rw [hFx, hUx, hUx, hUx, hρx, hρx, hρx] at hFφ
  linarith

theorem sin_comparison_sq {a φ₀ q φ : ℝ} (ha : 0 < a) (haπ : a < π) (hq : 0 ≤ q)
    (hφ0 : 0 ≤ φ) (hφa : φ ≤ a) :
    sin (a - φ) * cos (min π √((0 - φ₀) ^ 2 + q)) + sin φ * cos (min π √((a - φ₀) ^ 2 + q)) ≤
      sin a * cos (min π √((φ - φ₀) ^ 2 + q)) := by
  rcases hq.eq_or_lt with hq0 | hqpos
  · subst hq0
    have hcont : ∀ x : ℝ, Continuous fun s : ℝ => cos (min π √((x - φ₀) ^ 2 + s)) := fun x =>
      continuous_cos.comp (continuous_const.min (Real.continuous_sqrt.comp
        (continuous_const.add continuous_id)))
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hL := ((((hcont 0).tendsto 0).comp hlim).const_mul (sin (a - φ))).add
      (((hcont a).tendsto 0).comp hlim |>.const_mul (sin φ))
    have hR := (((hcont φ).tendsto 0).comp hlim).const_mul (sin a)
    refine le_of_tendsto_of_tendsto' hL hR fun n => ?_
    exact sin_comparison_of_pos ha haπ (by positivity) hφ0 hφa
  · exact sin_comparison_of_pos ha haπ hqpos hφ0 hφa

theorem sin_comparison {a B C φ : ℝ} (ha : 0 < a) (haπ : a < π) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h1 : C ≤ a + B) (h2 : a ≤ B + C) (h3 : B ≤ a + C) (hφ0 : 0 ≤ φ) (hφa : φ ≤ a) :
    sin (a - φ) * cos (min π B) + sin φ * cos (min π C) ≤
      sin a * cos (min π √(B ^ 2 + φ ^ 2 - φ * (a ^ 2 + B ^ 2 - C ^ 2) / a)) := by
  set φ₀ : ℝ := (a ^ 2 + B ^ 2 - C ^ 2) / (2 * a) with hφ₀
  have ha2 : (0 : ℝ) < 2 * a := by linarith
  have ha' : a ≠ 0 := ha.ne'
  have hX : |a ^ 2 + B ^ 2 - C ^ 2| ≤ 2 * a * B := by
    have k1 : 0 ≤ (C - a + B) * (C + a - B) := mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ (a + B - C) * (a + B + C) := mul_nonneg (by linarith) (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  have hφB : |φ₀| ≤ B := by
    rw [hφ₀, abs_div, abs_of_pos ha2, div_le_iff₀ ha2]
    linarith
  have hq : 0 ≤ B ^ 2 - φ₀ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg φ₀) hφB 2
    rw [sq_abs] at h
    linarith
  have h2φ : 2 * a * φ₀ = a ^ 2 + B ^ 2 - C ^ 2 := by
    rw [hφ₀]
    field_simp
  have h := sin_comparison_sq (φ₀ := φ₀) ha haπ hq hφ0 hφa
  have e0 : (0 - φ₀) ^ 2 + (B ^ 2 - φ₀ ^ 2) = B ^ 2 := by ring
  have ea : (a - φ₀) ^ 2 + (B ^ 2 - φ₀ ^ 2) = C ^ 2 := by
    linear_combination (-1 : ℝ) * h2φ
  have eφ : (φ - φ₀) ^ 2 + (B ^ 2 - φ₀ ^ 2) =
      B ^ 2 + φ ^ 2 - φ * (a ^ 2 + B ^ 2 - C ^ 2) / a := by
    rw [← h2φ]
    field_simp; ring
  rw [e0, ea, eφ, Real.sqrt_sq hB, Real.sqrt_sq hC] at h
  exact h

end

end B0108
