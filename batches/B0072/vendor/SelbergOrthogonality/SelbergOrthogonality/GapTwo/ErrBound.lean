module

public import SelbergOrthogonality.GapTwo.Setup
public import SelbergOrthogonality.GapTwo.IExpand
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

noncomputable section
open Real Complex Filter Topology MeasureTheory Set
open scoped ComplexConjugate

namespace Selberg.GapTwo

def KL (A : Archimedean) (σ : ℝ) : ℂ := (2 * π / A.degree) * cexp (σ * Lneg A)

def wl (A : Archimedean) (σ : ℝ) (ℓ : ℕ) : ℂ := (alphaL A ℓ - A.degree * σ) / A.degree

def Main (A : Archimedean) (f : Phase) (σ : ℝ) (P : UPhase) (ℓ n : ℕ) (u : ℂ) : ℂ :=
  Complex.Gamma u * cK A.degree (logB A) f (wl A σ ℓ) u *
    cexp (Eu A.degree σ f (wl A σ ℓ) u * Real.log n) *
    cexp (2 * π * I * (Phase.T A.degree (Real.exp (-logB A)) f).eval n) * UPhase.ev P u n

def Err (A : Archimedean) (cp cm : Fin 2 → ℂ) (f : Phase) (c σ : ℝ) (P : Fin 2 → UPhase)
    (n : ℕ) (u : ℂ) : ℂ :=
  XMn A cp cm f c σ n u - ∑ ℓ : Fin 2, cp ℓ * (KL A σ * Main A f σ (P ℓ) ℓ n u)

theorem Kn_eq (A : Archimedean) (σ : ℝ) (n : ℕ) :
    Kn A σ n (Lneg A) = KL A σ * (n : ℂ) ^ ((σ : ℂ) - 1) := by
  unfold Kn KL; ring

theorem npow_MTn {d Lr : ℝ} {f : Phase} {n : ℕ} (hn : n ≠ 0) (σ : ℝ) (w u : ℂ) :
    (n : ℂ) ^ ((σ : ℂ) - 1) * MTn d Lr f w n u = MT d Lr σ f w n u := by
  rw [MT_eq_MTn, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), ← Complex.natCast_log]
  ring_nf

theorem cK_bound (d Lr : ℝ) (f : Phase) (w : ℂ) (M : ℝ) :
    ∃ B : ℝ, ∀ u : ℂ, ‖u‖ ≤ M → ‖cK d Lr f w u‖ ≤ B := by
  have hc : Continuous (cK d Lr f w) := by unfold cK; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:ℂ) M).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨B, fun u hu => hB u (by simpa [Metric.mem_closedBall] using hu)⟩

theorem expE3 {d D κ σ m ℓ : ℝ} (hd : 0 < d) (hD1 : 0 ≤ D - 1) (hℓ : 0 ≤ ℓ)
    (hsm : 0 ≤ σ + κ * m) :
    σ - 1 + (((d + 1) / 2 - ℓ - d * σ) / d * D - κ * m * (D - 1) - 3 * D / (2 * d)) ≤
      -1 + D * (1 / 2 - 1 / d) := by
  have key : σ - 1 + (((d + 1) / 2 - ℓ - d * σ) / d * D - κ * m * (D - 1) - 3 * D / (2 * d)) =
      -((D - 1) * (σ + κ * m)) - 1 + D * (1 / 2 - 1 / d) - D * ℓ / d := by
    field_simp; ring
  rw [key]
  have h1 := mul_nonneg hD1 hsm
  have h2 : 0 ≤ D * ℓ / d := div_nonneg (mul_nonneg (by linarith) hℓ) hd.le
  linarith

theorem Eu_re (d σ : ℝ) (f : Phase) (w u : ℂ) :
    (Eu d σ f w u).re = σ - 1 - Dex d f / (2 * d) + w.re * Dex d f - f.lexp * (Dex d f - 1) * u.re := by
  have e : Eu d σ f w u = ((σ - 1 - Dex d f / (2 * d) : ℝ) : ℂ) + w * ((Dex d f : ℝ) : ℂ) -
      ((f.lexp * (Dex d f - 1) : ℝ) : ℂ) * u := by
    unfold Eu; push_cast; ring
  rw [e]
  simp [Complex.mul_re]
  rw [show 2 * (d : ℂ) = ((2 * d : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_div, Complex.ofReal_re]

theorem wl_re (A : Archimedean) (σ : ℝ) (ℓ : ℕ) :
    (wl A σ ℓ).re = ((A.degree + 1) / 2 - ℓ - A.degree * σ) / A.degree := by
  unfold wl
  rw [Complex.div_ofReal_re, Complex.sub_re, alphaL_re]
  simp

variable {A : Archimedean} {f : Phase} {c σ : ℝ} {cp cm : Fin 2 → ℂ} {δ C : ℝ}

namespace Setup

variable (S : Setup A f c σ cp cm δ C)
include S

theorem int_neg (ℓ : Fin 2) {n : ℕ} (hn : n ≠ 0) {u : ℂ} (hu : 0 < u.re) :
    Integrable (fun X : ℝ => (X : ℂ) ^ (-u - 1) * Tm A f X c σ (-1) ℓ n)
      (volume.restrict (Ioi (1:ℝ))) := by
  obtain ⟨B, hB⟩ := S.Tm_neg_bdd ℓ hn
  exact xm_integrable (Tm_meas A S.hf c σ (-1) ℓ n) hB hu

theorem int_pos (ℓ : Fin 2) {n : ℕ} (hn : n ≠ 0) {u : ℂ} (hu : 0 < u.re) :
    Integrable (fun X : ℝ => (X : ℂ) ^ (-u - 1) * Tm A f X c σ 1 ℓ n)
      (volume.restrict (Ioi (1:ℝ))) := by
  obtain ⟨K, hK⟩ := S.Tm_pos_bdd
  exact xm_integrable (Tm_meas A S.hf c σ 1 ℓ n) (fun X hX => hK ℓ X hX n hn) hu

theorem int_rm {n : ℕ} (hn : n ≠ 0) {u : ℂ} (hu : 0 < u.re) :
    Integrable (fun X : ℝ => (X : ℂ) ^ (-u - 1) * Rm A cp cm f X c σ n)
      (volume.restrict (Ioi (1:ℝ))) := by
  obtain ⟨B, hB⟩ := S.Rm_bdd
  exact xm_integrable (Rm_meas A cp cm S.hf c σ n) (fun X hX => hB X hX n hn) hu

theorem XMn_split {n : ℕ} (hn : n ≠ 0) {u : ℂ} (hu : 0 < u.re) :
    XMn A cp cm f c σ n u = ∑ ℓ : Fin 2, (cp ℓ * (Kn A σ n (Lneg A) *
      XI A.degree (logB A) f (alphaL A ℓ) σ n u) +
        cm ℓ * ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * Tm A f X c σ 1 ℓ n) +
      ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * Rm A cp cm f X c σ n := by
  have hpt : ∀ X : ℝ, (X : ℂ) ^ (-u - 1) * termN A cp cm f c σ n X =
      ∑ ℓ : Fin 2, (cp ℓ * ((X : ℂ) ^ (-u - 1) * Tm A f X c σ (-1) ℓ n) +
        cm ℓ * ((X : ℂ) ^ (-u - 1) * Tm A f X c σ 1 ℓ n)) +
      (X : ℂ) ^ (-u - 1) * Rm A cp cm f X c σ n := by
    intro X
    unfold termN
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  have hneg : ∀ ℓ : Fin 2, ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * Tm A f X c σ (-1) ℓ n =
      Kn A σ n (Lneg A) * XI A.degree (logB A) f (alphaL A ℓ) σ n u := by
    intro ℓ
    unfold XI
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
    rw [S.Tm_neg ℓ (lt_trans one_pos hX) hn]
    unfold Lneg
    ring
  have hI : ∀ ℓ : Fin 2, Integrable (fun X : ℝ => cp ℓ * ((X : ℂ) ^ (-u - 1) * Tm A f X c σ (-1) ℓ n) +
      cm ℓ * ((X : ℂ) ^ (-u - 1) * Tm A f X c σ 1 ℓ n)) (volume.restrict (Ioi (1:ℝ))) :=
    fun ℓ => ((S.int_neg ℓ hn hu).const_mul _).add ((S.int_pos ℓ hn hu).const_mul _)
  unfold XMn
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun ℓ _ => hI ℓ) (S.int_rm hn hu),
    integral_finsetSum _ fun ℓ _ => hI ℓ]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [integral_add ((S.int_neg ℓ hn hu).const_mul _) ((S.int_pos ℓ hn hu).const_mul _),
    integral_const_mul, integral_const_mul, hneg ℓ]

theorem Err_eq {n : ℕ} (hn : n ≠ 0) {u : ℂ} (hu : 0 < u.re) (P : Fin 2 → UPhase) :
    Err A cp cm f c σ P n u =
      ∑ ℓ : Fin 2, cp ℓ * (KL A σ * ((n : ℂ) ^ ((σ : ℂ) - 1) *
        (XI A.degree (logB A) f (alphaL A ℓ) σ n u - MTn A.degree (logB A) f (wl A σ ℓ) n u))) +
      ∑ ℓ : Fin 2, cp ℓ * (KL A σ * (MT A.degree (logB A) σ f (wl A σ ℓ) n u -
        Main A f σ (P ℓ) ℓ n u)) +
      ∑ ℓ : Fin 2, cm ℓ * (∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * Tm A f X c σ 1 ℓ n) +
      ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * Rm A cp cm f X c σ n := by
  unfold Err
  rw [S.XMn_split hn hu, Kn_eq]
  have h0 := npow_MTn (d := A.degree) (Lr := logB A) (f := f) hn σ (wl A σ (0 : Fin 2)) u
  have h1 := npow_MTn (d := A.degree) (Lr := logB A) (f := f) hn σ (wl A σ (1 : Fin 2)) u
  simp only [Fin.sum_univ_two]
  rw [← h0, ← h1]
  unfold wl
  ring

theorem Err_patch (P : Fin 2 → UPhase) {K : ℝ}
    (hK : ((A.degree + 1) / 2 - A.degree * σ) / A.degree * Dex A.degree f + 2 ≤ K)
    (hP : ∀ ℓ : Fin 2, ∀ M : ℝ, ∃ C : ℝ, ∀ᶠ ξ in atTop, ∀ u : ℂ, ‖u‖ ≤ M →
      ‖MT A.degree (logB A) σ f (wl A σ ℓ) ξ u -
        Complex.Gamma u * cK A.degree (logB A) f (wl A σ ℓ) u *
          cexp (Eu A.degree σ f (wl A σ ℓ) u * Real.log ξ) *
          cexp (2 * π * I * (Phase.T A.degree (Real.exp (-logB A)) f).eval ξ) *
          UPhase.ev (P ℓ) u ξ‖ ≤
        C * ‖Complex.Gamma u * cK A.degree (logB A) f (wl A σ ℓ) u‖ *
          ξ ^ ((Eu A.degree σ f (wl A σ ℓ) u).re - K))
    {m M : ℝ} (hm : 0 < m) (hsm : 0 ≤ σ + f.lexp * m) :
    ∃ n0 : ℕ, ∃ B β : ℝ, β < -1 ∧ ∀ n : ℕ, n0 ≤ n → ∀ u : ℂ, ‖u‖ ≤ M → m ≤ u.re →
      ‖Err A cp cm f c σ P n u‖ ≤ B * (n : ℝ) ^ β := by
  have hd1 := S.hd1
  have hd0 : 0 < A.degree := by linarith
  have hκ : 0 < f.lexp := S.hf.lexp_pos
  have hlow : 0 < f.lowexp := S.hf.lowexp_pos
  have hD1 : 0 < Dex A.degree f - 1 := Dex_sub_one_pos S.hf
  set D := Dex A.degree f with hDdef
  set β := max (max (σ - 1 - f.lowexp) (-1 + D * (1 / 2 - 1 / A.degree)))
    (max (-3) (σ + c - 1)) with hβdef
  have hβ1 : σ - 1 - f.lowexp ≤ β := le_trans (le_max_left _ _) (le_max_left _ _)
  have hβ2 : -1 + D * (1 / 2 - 1 / A.degree) ≤ β := le_trans (le_max_right _ _) (le_max_left _ _)
  have hβ3 : -3 ≤ β := le_trans (le_max_left _ _) (le_max_right _ _)
  have hβ4 : σ + c - 1 ≤ β := le_trans (le_max_right _ _) (le_max_right _ _)
  have hβ : β < -1 := by
    have h1 : σ - 1 - f.lowexp < -1 := by linarith [S.hσ0]
    have h2 : -1 + D * (1 / 2 - 1 / A.degree) < -1 := by
      have h3 : 1 / 2 < 1 / A.degree := by
        rw [div_lt_div_iff₀ (by norm_num) hd0]; linarith [S.hd2]
      have := mul_neg_of_pos_of_neg (by linarith : 0 < D) (by linarith : 1 / 2 - 1 / A.degree < 0)
      linarith
    have h4 : σ + c - 1 < -1 := by linarith [S.hσc]
    exact max_lt (max_lt h1 h2) (max_lt (by norm_num) h4)
  choose n0I CI hI using fun ℓ : Fin 2 => xI_err S.hd1 S.hf (logB A) (S.hp0 ℓ)
    (fun n hn => S.ray_neg_meas ℓ hn) hm (M := M)
  choose CM hCM using fun ℓ : Fin 2 => hP ℓ M
  obtain ⟨Gb, hGb⟩ := gamma_patch_bound hm M
  choose Bk hBk using fun ℓ : Fin 2 => cK_bound A.degree (logB A) f (wl A σ ℓ) M
  obtain ⟨Kp, hKp⟩ := S.Tm_pos_bdd
  obtain ⟨Bm, hBm⟩ := S.Rm_bdd
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually (Filter.eventually_all.2 hCM))
  set k2 := ‖(2 * π / A.degree : ℂ)‖
  set cP := ‖cexp (σ * Lpos A)‖
  set B1 := fun ℓ : Fin 2 => ‖cp ℓ‖ * ‖KL A σ‖ * (2 * |CI ℓ|)
  set B2 := fun ℓ : Fin 2 => ‖cp ℓ‖ * ‖KL A σ‖ * (|CM ℓ| * (Gb * Bk ℓ))
  set B3 := fun ℓ : Fin 2 => ‖cm ℓ‖ * (k2 * cP * |Kp ℓ| / m)
  refine ⟨max (max (n0I 0) (n0I 1)) (max N 1),
    (B1 0 + B1 1) + (B2 0 + B2 1) + (B3 0 + B3 1) + |Bm| / m, β, hβ, fun n hn u hu hmu => ?_⟩
  have hnI : ∀ ℓ : Fin 2, n0I ℓ ≤ n := fun ℓ => by
    fin_cases ℓ
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1' : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn0 : n ≠ 0 := by omega
  have hx1 : (1:ℝ) ≤ n := by exact_mod_cast hn1'
  have hx0 : (0:ℝ) < n := by linarith
  have hu0 : 0 < u.re := lt_of_lt_of_le hm hmu
  have hpow : ∀ e : ℝ, e ≤ β → (n : ℝ) ^ e ≤ (n : ℝ) ^ β := fun e he =>
    Real.rpow_le_rpow_of_exponent_le hx1 he
  have hnpow : ‖(n : ℂ) ^ ((σ : ℂ) - 1)‖ = (n : ℝ) ^ (σ - 1) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp
  have hpb : 0 ≤ (n : ℝ) ^ β := by positivity
  have hT1 : ∀ ℓ : Fin 2, ‖cp ℓ * (KL A σ * ((n : ℂ) ^ ((σ : ℂ) - 1) *
      (XI A.degree (logB A) f (alphaL A ℓ) σ n u - MTn A.degree (logB A) f (wl A σ ℓ) n u)))‖ ≤
        B1 ℓ * (n : ℝ) ^ β := by
    intro ℓ
    have h : ‖XI A.degree (logB A) f (alphaL A ℓ) σ n u - MTn A.degree (logB A) f (wl A σ ℓ) n u‖ ≤
        CI ℓ * ((n : ℝ) ^ (-f.lowexp) + (n : ℝ) ^ (((alphaL A ℓ).re - A.degree * σ) / A.degree * D -
          f.lexp * m * (D - 1) - 3 * D / (2 * A.degree))) := hI ℓ n (hnI ℓ) u hu hmu
    have hE : σ - 1 + (((alphaL A ℓ).re - A.degree * σ) / A.degree * D -
        f.lexp * m * (D - 1) - 3 * D / (2 * A.degree)) ≤ β := by
      rw [alphaL_re]
      exact (expE3 hd0 hD1.le (Nat.cast_nonneg _) hsm).trans hβ2
    have hE1 : σ - 1 + -f.lowexp ≤ β := by linarith
    rw [norm_mul, norm_mul, norm_mul, hnpow]
    calc ‖cp ℓ‖ * (‖KL A σ‖ * ((n : ℝ) ^ (σ - 1) *
          ‖XI A.degree (logB A) f (alphaL A ℓ) σ n u - MTn A.degree (logB A) f (wl A σ ℓ) n u‖))
        ≤ ‖cp ℓ‖ * (‖KL A σ‖ * ((n : ℝ) ^ (σ - 1) * (|CI ℓ| * ((n : ℝ) ^ (-f.lowexp) +
          (n : ℝ) ^ (((alphaL A ℓ).re - A.degree * σ) / A.degree * D -
            f.lexp * m * (D - 1) - 3 * D / (2 * A.degree)))))) := by
          gcongr
          exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ = ‖cp ℓ‖ * ‖KL A σ‖ * |CI ℓ| * ((n : ℝ) ^ (σ - 1 + -f.lowexp) +
          (n : ℝ) ^ (σ - 1 + (((alphaL A ℓ).re - A.degree * σ) / A.degree * D -
            f.lexp * m * (D - 1) - 3 * D / (2 * A.degree)))) := by
          rw [Real.rpow_add hx0, Real.rpow_add hx0]; ring
      _ ≤ ‖cp ℓ‖ * ‖KL A σ‖ * |CI ℓ| * ((n : ℝ) ^ β + (n : ℝ) ^ β) := by
          gcongr
      _ = B1 ℓ * (n : ℝ) ^ β := by simp only [B1]; ring
  have hT2 : ∀ ℓ : Fin 2, ‖cp ℓ * (KL A σ * (MT A.degree (logB A) σ f (wl A σ ℓ) n u -
      Main A f σ (P ℓ) ℓ n u))‖ ≤ B2 ℓ * (n : ℝ) ^ β := by
    intro ℓ
    have h := hN n hnN ℓ u hu
    have hG := hGb u hu hmu
    have hB := hBk ℓ u hu
    have hE : (Eu A.degree σ f (wl A σ ℓ) u).re - K ≤ β := by
      rw [Eu_re, wl_re]
      have h1 : ((A.degree + 1) / 2 - ((ℓ : ℕ) : ℝ) - A.degree * σ) / A.degree * D ≤
          ((A.degree + 1) / 2 - A.degree * σ) / A.degree * D := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (ℓ : ℕ)]) hd0.le) (by linarith)
      have h2 : 0 ≤ f.lexp * (D - 1) * u.re := mul_nonneg (mul_nonneg hκ.le hD1.le) hu0.le
      have h3 : 0 ≤ D / (2 * A.degree) := div_nonneg (by linarith) (by positivity)
      linarith [S.hσ0]
    have hGB : ‖Complex.Gamma u * cK A.degree (logB A) f (wl A σ ℓ) u‖ ≤ Gb * Bk ℓ := by
      rw [norm_mul]
      exact mul_le_mul hG hB (norm_nonneg _) ((norm_nonneg _).trans hG)
    rw [norm_mul, norm_mul]
    calc ‖cp ℓ‖ * (‖KL A σ‖ * ‖MT A.degree (logB A) σ f (wl A σ ℓ) n u - Main A f σ (P ℓ) ℓ n u‖)
        ≤ ‖cp ℓ‖ * (‖KL A σ‖ * (|CM ℓ| * (Gb * Bk ℓ) * (n : ℝ) ^ β)) := by
          gcongr
          refine h.trans ?_
          have h0 : 0 ≤ Gb * Bk ℓ := (norm_nonneg _).trans hGB
          calc CM ℓ * ‖Complex.Gamma u * cK A.degree (logB A) f (wl A σ ℓ) u‖ *
                (n : ℝ) ^ ((Eu A.degree σ f (wl A σ ℓ) u).re - K)
              ≤ |CM ℓ| * ‖Complex.Gamma u * cK A.degree (logB A) f (wl A σ ℓ) u‖ *
                (n : ℝ) ^ ((Eu A.degree σ f (wl A σ ℓ) u).re - K) := by
                gcongr; exact le_abs_self _
            _ ≤ |CM ℓ| * (Gb * Bk ℓ) * (n : ℝ) ^ β := by
                gcongr
      _ = B2 ℓ * (n : ℝ) ^ β := by simp only [B2]; ring
  have hT3 : ∀ ℓ : Fin 2, ‖cm ℓ * (∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * Tm A f X c σ 1 ℓ n)‖ ≤
      B3 ℓ * (n : ℝ) ^ β := by
    intro ℓ
    have h := xmellin_bound (Tm_meas A S.hf c σ 1 ℓ n) (fun X hX => hKp ℓ X hX n hn0) hu0
    have hKn : ‖Kn A σ n (Lpos A)‖ = k2 * ((n : ℝ) ^ (σ - 1) * cP) := by
      unfold Kn; rw [norm_mul, norm_mul, hnpow]
    have hE : σ - 1 + -f.lowexp ≤ β := by linarith
    rw [norm_mul]
    calc ‖cm ℓ‖ * ‖∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * Tm A f X c σ 1 ℓ n‖
        ≤ ‖cm ℓ‖ * (‖Kn A σ n (Lpos A)‖ * (|Kp ℓ| * (n : ℝ) ^ (-f.lowexp)) / m) := by
          gcongr
          refine h.trans ?_
          calc ‖Kn A σ n (Lpos A)‖ * (Kp ℓ * (n : ℝ) ^ (-f.lowexp)) / u.re
              ≤ ‖Kn A σ n (Lpos A)‖ * (|Kp ℓ| * (n : ℝ) ^ (-f.lowexp)) / u.re := by
                gcongr; exact le_abs_self _
            _ ≤ _ := by gcongr
      _ = ‖cm ℓ‖ * (k2 * cP * |Kp ℓ| / m) * (n : ℝ) ^ (σ - 1 + -f.lowexp) := by
          rw [hKn, Real.rpow_add hx0]; ring
      _ ≤ B3 ℓ * (n : ℝ) ^ β := by
          simp only [B3]
          gcongr
  have hT4 : ‖∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * Rm A cp cm f X c σ n‖ ≤
      |Bm| / m * (n : ℝ) ^ β := by
    have h := xmellin_bound (Rm_meas A cp cm S.hf c σ n) (fun X hX => hBm X hX n hn0) hu0
    refine h.trans ?_
    calc Bm * (n : ℝ) ^ (σ + c - 1) / u.re ≤ |Bm| * (n : ℝ) ^ (σ + c - 1) / u.re := by
          gcongr; exact le_abs_self _
      _ ≤ |Bm| * (n : ℝ) ^ (σ + c - 1) / m := by gcongr
      _ ≤ |Bm| * (n : ℝ) ^ β / m := by gcongr
      _ = |Bm| / m * (n : ℝ) ^ β := by ring
  rw [S.Err_eq hn0 hu0 P]
  simp only [Fin.sum_univ_two, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hT4)
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add (hT3 0) (hT3 1))))
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hT1 0) (hT1 1)))
    ((norm_add_le _ _).trans (add_le_add (hT2 0) (hT2 1))))

end Setup

theorem Setup.Err_holo (S : Setup A f c σ cp cm δ C) (P : Fin 2 → UPhase) {n : ℕ} (hn : n ≠ 0) :
    DifferentiableOn ℂ (Err A cp cm f c σ P n) {u | 0 < u.re} := by
  unfold Err
  refine (S.XMn_holo hn).sub (DifferentiableOn.fun_sum fun ℓ _ => ?_)
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.const_mul
  unfold Main
  have hΓ : DifferentiableOn ℂ Complex.Gamma {u | 0 < u.re} := by
    intro u hu
    refine (Complex.differentiableAt_Gamma u fun m hm => ?_).differentiableWithinAt
    have hr := congrArg Complex.re hm
    simp at hr
    change 0 < u.re at hu
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine (((hΓ.mul ?_).mul ?_).mul (differentiableOn_const _)).mul ?_
  · unfold cK; fun_prop
  · unfold Eu; fun_prop
  · unfold UPhase.ev Finsupp.sum
    exact DifferentiableOn.fun_sum fun e _ => ((P ℓ e).differentiable.differentiableOn).mul_const _

theorem Setup.errsum_patch {a : Coeff} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (S : Setup A f c 0 cp cm δ C) (P : Fin 2 → UPhase) {m M : ℝ} (hm : 0 < m)
    (hb : ∃ n0 : ℕ, ∃ B β : ℝ, β < -1 ∧ ∀ n : ℕ, n0 ≤ n → ∀ u : ℂ, ‖u‖ ≤ M → m ≤ u.re →
      ‖Err A cp cm f c 0 P n u‖ ≤ B * (n : ℝ) ^ β) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ n u, ‖u‖ ≤ M → m ≤ u.re →
      ‖conj (a n) * Err A cp cm f c 0 P n u‖ ≤ v n := by
  obtain ⟨N, B, β, hβ, hB⟩ := hb
  let F : ℕ → ℂ → ℂ := fun n u => conj (a n) * Err A cp cm f c 0 P n u
  let U : Set ℂ := {u | m ≤ u.re} ∩ Metric.closedBall 0 M
  have hU : IsCompact U := (isCompact_closedBall _ _).of_isClosed_subset
    ((isClosed_le continuous_const Complex.continuous_re).inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hcont : ∀ n, ContinuousOn (F n) U := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : F 0 = fun _ => 0 := by funext u; simp [F]
      rw [this]; exact continuousOn_const
    exact ((S.Err_holo P hn).const_mul _).continuousOn.mono fun u hu => lt_of_lt_of_le hm hu.1
  choose K hK using fun n => hU.exists_bound_of_continuousOn (hcont n)
  let v : ℕ → ℝ := fun n => if n < N then K n else ‖a n‖ * |B| * (n : ℝ) ^ β
  have hs : Summable fun n : ℕ => ‖a n‖ * (n : ℝ) ^ β := by
    have hs := (h.series ((-β : ℝ) : ℂ) (by simp; linarith)).LSeriesSummable
    refine hs.norm.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.norm_term_eq]
    simp only [hn, ↓reduceIte, Complex.ofReal_re]
    rw [Real.rpow_neg (Nat.cast_nonneg _), div_inv_eq_mul]
  have hvs : Summable v := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun n => ‖a n‖ * (n : ℝ) ^ β * |B|) (hs.mul_right _) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    change ‖(if n < N then K n else ‖a n‖ * |B| * (n : ℝ) ^ β)‖ ≤ _
    rw [ite_eq_right (not_lt_of_ge hn), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring_nf
    rfl
  refine ⟨v, hvs, fun n u hnorm hre => ?_⟩
  by_cases hn : n < N
  · exact (by simpa [v, hn, F] using hK n u ⟨hre, mem_closedBall_zero_iff.2 hnorm⟩)
  · change _ ≤ if n < N then K n else _
    rw [ite_eq_right hn, norm_mul, Complex.norm_conj]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hB n (le_of_not_gt hn) u hnorm hre).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (norm_nonneg _)



end Selberg.GapTwo
