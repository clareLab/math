module

public import SelbergOrthogonality.GapTwo.IMain
public import SelbergOrthogonality.GapTwo.UExp

@[expose] public section

noncomputable section
open Real Complex Filter Topology Asymptotics

namespace Selberg.GapTwo

variable {d Lr : ℝ} {f : Phase}

theorem UPhase.tendsto_ev {P : UPhase} (hP : UPhase.Neg P) (u : ℂ) :
    Tendsto (fun x => UPhase.ev P u x) atTop (𝓝 ((P 0).eval u)) := by
  have h : ∀ e ∈ P.support, Tendsto (fun x : ℝ => (P e).eval u * ((x ^ e : ℝ) : ℂ)) atTop
      (𝓝 (if e = 0 then (P e).eval u else 0)) := by
    intro e he
    by_cases h0 : e = 0
    · subst h0
      simp only [Real.rpow_zero, Complex.ofReal_one, mul_one, ite_true]
      exact tendsto_const_nhds
    · have hneg : e < 0 := lt_of_le_of_ne (hP e he) h0
      rw [ite_eq_right h0]
      have h1 : Tendsto (fun x : ℝ => x ^ e) atTop (𝓝 0) := by
        have := tendsto_rpow_neg_atTop (show 0 < -e by linarith)
        simpa using this
      have h2 : Tendsto (fun x : ℝ => ((x ^ e : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa using h1.ofReal
      simpa using h2.const_mul ((P e).eval u)
  have hs := tendsto_finsetSum P.support h
  rw [Finset.sum_ite_eq'] at hs
  have hv : (if (0:ℝ) ∈ P.support then (P 0).eval u else 0) = (P 0).eval u := by
    split_ifs with h0
    · rfl
    · rw [Finsupp.notMem_support_iff.1 h0, Polynomial.eval_zero]
  rw [hv] at hs
  exact hs

theorem tendsto_cexp_Zu (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) (w u : ℂ) :
    Tendsto (fun ξ => cexp (Zu d Lr f w u ξ)) atTop (𝓝 1) := by
  have hq : 0 < Real.exp (-Lr) := Real.exp_pos _
  have h1 := (hasExp_ell1 hq hd hf).2
  have h2 := (hasExp_ell2 hq hd hf).2
  have h3 := (hasExp_Rres hq hd hf).2
  have hc : ∀ {g : ℝ → ℝ}, Tendsto g atTop (𝓝 0) → Tendsto (fun ξ => ((g ξ : ℝ) : ℂ)) atTop (𝓝 0) :=
    fun hg => by simpa using hg.ofReal
  have hZ : Tendsto (fun ξ => Zu d Lr f w u ξ) atTop (𝓝 0) := by
    unfold Zu
    have := (((hc h1).const_mul (w - 1 / (2 * d) + (-(f.lexp : ℂ)) * u)).add
      ((hc h2).const_mul (-(1 / 2 : ℂ) + 0 * u))).add ((hc h3).const_mul (2 * π * I + 0 * u))
    simpa using this
  simpa using hZ.cexp

theorem uexp_Z_one (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) (w : ℂ) {K : ℝ} (hK : 0 < K) :
    ∃ P : UPhase, UPhase.Neg P ∧ (∀ u : ℂ, (P 0).eval u = 1) ∧ ∀ M : ℝ, ∃ C : ℝ,
      ∀ᶠ ξ in atTop, ∀ u : ℂ, ‖u‖ ≤ M →
        ‖cexp (Zu d Lr f w u ξ) - UPhase.ev P u ξ‖ ≤ C * ξ ^ (-K) := by
  obtain ⟨P, hP, hb⟩ := uexp_Z hd hf Lr w K
  refine ⟨P, hP, fun u => ?_, hb⟩
  obtain ⟨C, hC⟩ := hb ‖u‖
  have hd0 : Tendsto (fun ξ => cexp (Zu d Lr f w u ξ) - UPhase.ev P u ξ) atTop (𝓝 0) := by
    have hK0 : Tendsto (fun ξ : ℝ => C * ξ ^ (-K)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop hK).const_mul C
      simpa using this
    refine squeeze_zero_norm' ?_ hK0
    filter_upwards [hC] with ξ h
    exact h u le_rfl
  have hev : Tendsto (fun ξ => UPhase.ev P u ξ) atTop (𝓝 1) := by
    have := (tendsto_cexp_Zu hd hf Lr w u).sub hd0
    simpa using this
  exact tendsto_nhds_unique (UPhase.tendsto_ev hP u) hev

theorem norm_cexp_Eu_log (z : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    ‖cexp (z * Real.log ξ)‖ = ξ ^ z.re := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos hξ]
  congr 1
  simp [Complex.mul_re]
  ring

theorem norm_cexp_phase (t : ℝ) : ‖cexp (2 * π * I * t)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem MT_expand (hd : 1 < d) (hf : f.Good d) (Lr σ₀ : ℝ) (w : ℂ) {K : ℝ} (hK : 0 < K) :
    ∃ P : UPhase, UPhase.Neg P ∧ (∀ u : ℂ, (P 0).eval u = 1) ∧ ∀ M : ℝ, ∃ C : ℝ,
      ∀ᶠ ξ in atTop, ∀ u : ℂ, ‖u‖ ≤ M →
        ‖MT d Lr σ₀ f w ξ u - Complex.Gamma u * cK d Lr f w u * cexp (Eu d σ₀ f w u * Real.log ξ) *
            cexp (2 * π * I * (Phase.T d (Real.exp (-Lr)) f).eval ξ) * UPhase.ev P u ξ‖ ≤
          C * ‖Complex.Gamma u * cK d Lr f w u‖ * ξ ^ ((Eu d σ₀ f w u).re - K) := by
  obtain ⟨P, hP, h1, hb⟩ := uexp_Z_one hd hf Lr w hK
  refine ⟨P, hP, h1, fun M => ?_⟩
  obtain ⟨C, hC⟩ := hb M
  refine ⟨C, ?_⟩
  filter_upwards [hC, MT_eq hd hf Lr σ₀ w, eventually_gt_atTop 0] with ξ hξC hMT hξ u hu
  rw [hMT u]
  have e : Complex.Gamma u * cK d Lr f w u * cexp (Eu d σ₀ f w u * Real.log ξ) *
        cexp (2 * π * I * (Phase.T d (Real.exp (-Lr)) f).eval ξ) * cexp (Zu d Lr f w u ξ) -
      Complex.Gamma u * cK d Lr f w u * cexp (Eu d σ₀ f w u * Real.log ξ) *
        cexp (2 * π * I * (Phase.T d (Real.exp (-Lr)) f).eval ξ) * UPhase.ev P u ξ =
      (Complex.Gamma u * cK d Lr f w u) * cexp (Eu d σ₀ f w u * Real.log ξ) *
        cexp (2 * π * I * (Phase.T d (Real.exp (-Lr)) f).eval ξ) *
          (cexp (Zu d Lr f w u ξ) - UPhase.ev P u ξ) := by ring
  rw [e, norm_mul, norm_mul, norm_mul, norm_cexp_Eu_log _ hξ, norm_cexp_phase, mul_one]
  have hp : 0 ≤ ξ ^ (Eu d σ₀ f w u).re := by positivity
  calc ‖Complex.Gamma u * cK d Lr f w u‖ * ξ ^ (Eu d σ₀ f w u).re *
        ‖cexp (Zu d Lr f w u ξ) - UPhase.ev P u ξ‖
      ≤ ‖Complex.Gamma u * cK d Lr f w u‖ * ξ ^ (Eu d σ₀ f w u).re * (C * ξ ^ (-K)) := by
        gcongr; exact hξC u hu
    _ = C * ‖Complex.Gamma u * cK d Lr f w u‖ * ξ ^ ((Eu d σ₀ f w u).re - K) := by
        rw [sub_eq_add_neg, Real.rpow_add hξ]; ring

end Selberg.GapTwo
