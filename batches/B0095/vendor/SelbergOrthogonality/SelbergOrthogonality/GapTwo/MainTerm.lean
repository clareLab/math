module

public import SelbergOrthogonality.GapTwo.GaussN
public import SelbergOrthogonality.GapTwo.UExp

@[expose] public section

noncomputable section
open Real Complex Filter Topology

namespace Selberg.GapTwo

variable {d Lr : ℝ} {f : Phase}

def ell1 (d q : ℝ) (f : Phase) (ξ : ℝ) : ℝ := Real.log (1 + zcrit d q f ξ)

def cT (d q : ℝ) (f : Phase) : ℝ := limUnder atTop fun ξ => critVal d q f ξ - (Phase.T d q f).eval ξ

def Rres (d q : ℝ) (f : Phase) (ξ : ℝ) : ℝ := critVal d q f ξ - (Phase.T d q f).eval ξ - cT d q f

def Dex (d : ℝ) (f : Phase) : ℝ := d * f.lexp / (d * f.lexp - 1)

def Eu (d σ₀ : ℝ) (f : Phase) (w u : ℂ) : ℂ :=
  (σ₀ - 1) + w * Dex d f - f.lexp * u * (Dex d f - 1) - Dex d f / (2 * d)

def cK (d Lr : ℝ) (f : Phase) (w u : ℂ) : ℂ :=
  (1 - I) * (Real.sqrt π : ℂ) * cexp (w * ((Lr : ℂ) - I * π * d / 2) +
    (w - f.lexp * u) * (-(Lr : ℂ) + Real.log (C₀ d (Real.exp (-Lr)) f)) -
    Real.log (C₀ d (Real.exp (-Lr)) f) / (2 * d) - Real.log (aInf d f) / 2 +
    2 * π * I * cT d (Real.exp (-Lr)) f)

def Zu (d Lr : ℝ) (f : Phase) (w u : ℂ) (ξ : ℝ) : ℂ :=
  (w - 1 / (2 * d) + (-(f.lexp : ℂ)) * u) * ell1 d (Real.exp (-Lr)) f ξ +
    (-(1 / 2 : ℂ) + 0 * u) * ell2 d (Real.exp (-Lr)) f ξ +
    (2 * π * I + 0 * u) * Rres d (Real.exp (-Lr)) f ξ

def MT (d Lr σ₀ : ℝ) (f : Phase) (w : ℂ) (ξ : ℝ) (u : ℂ) : ℂ :=
  cexp ((σ₀ - 1) * Real.log ξ) * cexp (w * ((Lr : ℂ) - I * π * d / 2 + Real.log ξ)) *
    cexp (w * Lsd d Lr f ξ) *
    (Complex.Gamma u * cexp (-u * (f.lexp * Lsd d Lr f ξ)) *
      ((1 - I) * cexp (I * Lam d Lr f ξ * Dk d f.support (bsd d Lr f ξ) 0) *
        (Real.sqrt (π / (Lam d Lr f ξ * aCrit d (Real.exp (-Lr)) f ξ)) : ℂ)))

theorem hasExp_ell1 {q : ℝ} (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    HasExp (ell1 d q f) ∧ Tendsto (ell1 d q f) atTop (𝓝 0) :=
  let h := hasExp_zcrit hq hd hf
  hasExp_log_one_add h.1 h.2

theorem hasExp_Rres {q : ℝ} (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    HasExp (Rres d q f) ∧ Tendsto (Rres d q f) atTop (𝓝 0) := by
  obtain ⟨c₀, h1, h2⟩ := hasExp_critVal_sub hq hd hf
  have ht : Tendsto (fun ξ => critVal d q f ξ - (Phase.T d q f).eval ξ) atTop (𝓝 c₀) := by
    have := h2.add_const c₀
    simpa using this
  have hc : cT d q f = c₀ := ht.limUnder_eq
  have hR : Rres d q f = fun ξ => critVal d q f ξ - (Phase.T d q f).eval ξ - c₀ := by
    funext ξ; rw [Rres, hc]
  rw [hR]
  exact ⟨h1, h2⟩

theorem uexp_Z (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) (w : ℂ) :
    UExp fun u ξ => cexp (Zu d Lr f w u ξ) := by
  have hq : 0 < Real.exp (-Lr) := Real.exp_pos _
  obtain ⟨h1, h1'⟩ := hasExp_ell1 hq hd hf
  obtain ⟨h2, h2'⟩ := hasExp_ell2 hq hd hf
  obtain ⟨h3, h3'⟩ := hasExp_Rres hq hd hf
  have := ((UExp.cexp_affine h1 h1' (w - 1 / (2 * d)) (-(f.lexp : ℂ))).mul
    (UExp.cexp_affine h2 h2' (-(1 / 2 : ℂ)) 0)).mul (UExp.cexp_affine h3 h3' (2 * π * I) 0)
  have heq : (fun u ξ => cexp (Zu d Lr f w u ξ)) = fun u ξ =>
      cexp ((w - 1 / (2 * d) + (-(f.lexp : ℂ)) * u) * ell1 d (Real.exp (-Lr)) f ξ) *
        cexp ((-(1 / 2 : ℂ) + 0 * u) * ell2 d (Real.exp (-Lr)) f ξ) *
        cexp ((2 * π * I + 0 * u) * Rres d (Real.exp (-Lr)) f ξ) := by
    funext u ξ
    rw [Zu, Complex.exp_add, Complex.exp_add]
  rw [heq]
  exact this

theorem sqrt_eq_exp {y : ℝ} (hy : 0 < y) : Real.sqrt y = Real.exp (Real.log y / 2) := by
  rw [← Real.sqrt_sq (Real.exp_pos (Real.log y / 2)).le, ← Real.exp_nat_mul]
  congr 2
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log hy]

theorem Lam_Dk0 (_hd : 1 < d) (_hf : f.Good d) {ξ : ℝ} (hξ : 0 < ξ)
    (hx : 0 < critPt d (Real.exp (-Lr)) f ξ) :
    Lam d Lr f ξ * Dk d f.support (bsd d Lr f ξ) 0 = 2 * π * critVal d (Real.exp (-Lr)) f ξ := by
  have hΛ := Lam_pos d Lr f ξ
  unfold Dk bsd critVal realPhi
  rw [Phase.eval_eq_sum, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), ← Lam_eq hξ hx]
  simp only [pow_zero, mul_one]
  rw [mul_sub, mul_one, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have hy : 0 < Real.exp (-Lr) * critPt d (Real.exp (-Lr)) f ξ / ξ := by positivity
  have hL : Real.exp (e * Lsd d Lr f ξ) = (Real.exp (-Lr) * critPt d (Real.exp (-Lr)) f ξ / ξ) ^ e := by
    unfold Lsd
    rw [Real.rpow_def_of_pos hy, mul_comm]
  rw [hL]
  field_simp

theorem MT_eq (hd : 1 < d) (hf : f.Good d) (Lr σ₀ : ℝ) (w : ℂ) :
    ∀ᶠ ξ in atTop, ∀ u : ℂ, MT d Lr σ₀ f w ξ u =
      Complex.Gamma u * cK d Lr f w u * cexp (Eu d σ₀ f w u * Real.log ξ) *
        cexp (2 * π * I * (Phase.T d (Real.exp (-Lr)) f).eval ξ) * cexp (Zu d Lr f w u ξ) := by
  have hq : 0 < Real.exp (-Lr) := Real.exp_pos _
  set q := Real.exp (-Lr) with hqdef
  have hd0 : 0 < d := by linarith
  have hC := C₀_pos hq hd0 hf
  have hdk : 1 < d * f.lexp := hf.2.1
  have hA := aInf_pos hd hf
  obtain ⟨-, hz0⟩ := hasExp_zcrit hq hd hf
  obtain ⟨-, ha0⟩ := hasExp_aCrit hq hd hf
  filter_upwards [crit_sum hq hd hf, eventually_gt_atTop 0,
    hz0.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
    ha0.eventually (Ioi_mem_nhds hA)] with ξ hsum hξ hz ha u
  have hx1 : 1 ≤ critPt d q f ξ := hsum.2.2.2
  have hx : 0 < critPt d q f ξ := by linarith
  have ha' : 0 < aCrit d q f ξ := ha
  have hz' : 0 < 1 + zcrit d q f ξ := by have : -1 < zcrit d q f ξ := hz; linarith
  have hΛ := Lam_pos d Lr f ξ
  have hpow : 0 < ξ ^ Dex d f := Real.rpow_pos_of_pos hξ _
  have h1z : 1 + zcrit d q f ξ = critPt d q f ξ / (C₀ d q f * ξ ^ Dex d f) := by
    unfold zcrit Dex; ring
  have hx0 : critPt d q f ξ = C₀ d q f * ξ ^ Dex d f * (1 + zcrit d q f ξ) := by
    rw [h1z]; field_simp
  have hlogx : Real.log (critPt d q f ξ) =
      Real.log (C₀ d q f) + Dex d f * Real.log ξ + ell1 d q f ξ := by
    rw [hx0, Real.log_mul (by positivity) hz'.ne', Real.log_mul hC.ne' hpow.ne',
      Real.log_rpow hξ, ell1]
  have hLsd : Lsd d Lr f ξ = -Lr + Real.log (C₀ d q f) + (Dex d f - 1) * Real.log ξ +
      ell1 d q f ξ := by
    rw [Lsd_eq hξ hx, hlogx]; ring
  have hlogΛ : Real.log (Lam d Lr f ξ) = Real.log (critPt d q f ξ) / d := by
    rw [Lam_eq hξ hx, Real.log_rpow hx]; ring
  have hloga : Real.log (aCrit d q f ξ) = Real.log (aInf d f) + ell2 d q f ξ := by
    rw [ell2, show 1 + (aCrit d q f ξ / aInf d f - 1) = aCrit d q f ξ / aInf d f by ring,
      Real.log_div ha'.ne' hA.ne']
    ring
  have hsq : Real.sqrt (π / (Lam d Lr f ξ * aCrit d q f ξ)) =
      Real.sqrt π * Real.exp (-(Real.log (Lam d Lr f ξ) + Real.log (aCrit d q f ξ)) / 2) := by
    rw [Real.sqrt_div' _ (by positivity : 0 ≤ Lam d Lr f ξ * aCrit d q f ξ),
      sqrt_eq_exp (by positivity : 0 < Lam d Lr f ξ * aCrit d q f ξ),
      Real.log_mul hΛ.ne' ha'.ne', div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  have hcrit := Lam_Dk0 (Lr := Lr) hd hf hξ hx
  have hR : critVal d q f ξ = (Phase.T d q f).eval ξ + cT d q f + Rres d q f ξ := by
    rw [Rres]; ring
  have hDk : (I * (Lam d Lr f ξ : ℂ) * (Dk d f.support (bsd d Lr f ξ) 0 : ℂ)) =
      2 * π * I * (((Phase.T d q f).eval ξ : ℂ) + cT d q f + Rres d q f ξ) := by
    have h1 : ((Lam d Lr f ξ * Dk d f.support (bsd d Lr f ξ) 0 : ℝ) : ℂ) =
        ((2 * π * critVal d q f ξ : ℝ) : ℂ) := by rw [hcrit]
    rw [hR] at h1
    push_cast at h1
    linear_combination I * h1
  have hS : MT d Lr σ₀ f w ξ u = Complex.Gamma u * ((1 - I) * (Real.sqrt π : ℂ)) *
      cexp (((σ₀ : ℂ) - 1) * Real.log ξ + w * ((Lr : ℂ) - I * π * d / 2 + Real.log ξ) +
        w * Lsd d Lr f ξ + -u * (f.lexp * Lsd d Lr f ξ) +
        2 * π * I * (((Phase.T d q f).eval ξ : ℂ) + cT d q f + Rres d q f ξ) +
        -((Real.log (Lam d Lr f ξ) : ℂ) + Real.log (aCrit d q f ξ)) / 2) := by
    unfold MT
    rw [hsq, hDk]
    push_cast
    simp only [Complex.exp_add]
    ring
  have hT : Complex.Gamma u * cK d Lr f w u * cexp (Eu d σ₀ f w u * Real.log ξ) *
      cexp (2 * π * I * (Phase.T d q f).eval ξ) * cexp (Zu d Lr f w u ξ) =
      Complex.Gamma u * ((1 - I) * (Real.sqrt π : ℂ)) *
        cexp ((w * ((Lr : ℂ) - I * π * d / 2) +
          (w - f.lexp * u) * (-(Lr : ℂ) + Real.log (C₀ d q f)) -
          Real.log (C₀ d q f) / (2 * d) - Real.log (aInf d f) / 2 +
          2 * π * I * cT d q f) + Eu d σ₀ f w u * Real.log ξ +
          2 * π * I * (Phase.T d q f).eval ξ + Zu d Lr f w u ξ) := by
    unfold cK
    simp only [Complex.exp_add]
    ring
  rw [hS, hT]
  congr 2
  unfold Eu Zu
  rw [hlogΛ, hloga, hLsd, hlogx, ← hqdef]
  unfold Dex
  push_cast
  ring

end Selberg.GapTwo
