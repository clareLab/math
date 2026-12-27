module

public import SelbergOrthogonality.GapTwo.Gauss
public import SelbergOrthogonality.GapTwo.PsiTaylor
public import SelbergOrthogonality.GapTwo.ISplit
public import SelbergOrthogonality.GapTwo.MainExp

@[expose] public section

noncomputable section
open Real Complex Filter Topology MeasureTheory

namespace Selberg.GapTwo

variable {d Lr : ℝ} {f : Phase}

def bsd (d Lr : ℝ) (f : Phase) (n e : ℝ) : ℝ :=
  2 * π * f e * Real.exp (e * Lsd d Lr f n) / Lam d Lr f n

def Gn (d Lr : ℝ) (f : Phase) (n : ℝ) (v : ℂ) : ℂ :=
  ∫ t in (-(Lam d Lr f n ^ (-(2 / 5 : ℝ))))..(Lam d Lr f n ^ (-(2 / 5 : ℝ))),
    cexp (I * Lam d Lr f n * Psi d f.support (bsd d Lr f n) ((1 - I) * t) + v * ((1 - I) * t)) *
      (1 - I)

theorem ev_bsd (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) :
    ∀ᶠ ξ in atTop, bsd d Lr f ξ = bc d (Real.exp (-Lr)) f ξ := by
  filter_upwards [crit_sum (Real.exp_pos (-Lr)) hd hf, eventually_gt_atTop 0] with ξ h hξ
  funext e
  exact bsd_eq hd hf hξ (by linarith [h.2.2.2]) e

theorem ev_Lam_ge_one (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) :
    ∀ᶠ ξ in atTop, 1 ≤ Lam d Lr f ξ := by
  filter_upwards [crit_sum (Real.exp_pos (-Lr)) hd hf, eventually_gt_atTop 0] with ξ h hξ
  have hx : 1 ≤ critPt d (Real.exp (-Lr)) f ξ := h.2.2.2
  rw [Lam_eq hξ (by linarith)]
  exact Real.one_le_rpow hx (div_nonneg zero_le_one (by linarith))

theorem ev_bc_bound (hd : 1 < d) (hf : f.Good d) (q : ℝ) (hq : 0 < q) :
    ∀ᶠ ξ in atTop, ∀ e ∈ f.support, |bc d q f ξ e| ≤ 1 / (d * f.lexp) + 1 := by
  have hκ := hf.lexp_pos
  have hd0 : 0 < d := by linarith
  filter_upwards [bc_lead_close hq hd hf 1 one_pos] with ξ h e he
  have hpos : 0 < 1 / (d * f.lexp) := by positivity
  by_cases hek : e = f.lexp
  · rw [hek]
    have := abs_le.1 h.1
    rw [abs_le]
    constructor <;> linarith
  · have := h.2 e (Finset.mem_erase.2 ⟨hek, he⟩)
    linarith

theorem gauss_n (hd : 1 < d) (hf : f.Good d) (Lr M : ℝ) :
    ∃ C : ℝ, ∀ᶠ ξ in atTop, ∀ v : ℂ, ‖v‖ ≤ M →
      ‖Gn d Lr f ξ v - (1 - I) * cexp (I * Lam d Lr f ξ * Dk d f.support (bsd d Lr f ξ) 0) *
          (Real.sqrt (π / (Lam d Lr f ξ * aCrit d (Real.exp (-Lr)) f ξ)) : ℂ)‖ ≤
        C * Lam d Lr f ξ ^ (-(3 / 2 : ℝ)) := by
  have hq : 0 < Real.exp (-Lr) := Real.exp_pos _
  set q := Real.exp (-Lr) with hqdef
  set S := f.support
  set B : ℝ := 1 / (d * f.lexp) + 1
  set a₀ : ℝ := aInf d f / 2
  have ha₀ : 0 < a₀ := by have := aInf_pos hd hf; positivity
  set M3 : ℝ := (|1 / d| ^ 3 + ∑ e ∈ S, B * |e| ^ 3) / 6
  set M4 : ℝ := 16 * (|1 / d| ^ 4 * Real.exp (|1 / d| * 2) + ∑ e ∈ S, B * (|e| ^ 4 * Real.exp (|e| * 2)))
  set M' : ℝ := max M (max M3 M4)
  obtain ⟨C, hC⟩ := gauss_approx (M := M') ha₀
  refine ⟨2 * C, ?_⟩
  have hlim := (hasExp_aCrit hq hd hf).2
  have ha : ∀ᶠ ξ in atTop, a₀ ≤ aCrit d q f ξ :=
    hlim.eventually (eventually_ge_nhds (by have := aInf_pos hd hf; show aInf d f / 2 < aInf d f; linarith))
  filter_upwards [ev_bsd hd hf Lr, crit_sum hq hd hf, ev_bc_bound hd hf q hq, ha,
    ev_Lam_ge_one hd hf Lr] with ξ hb hsum hB haξ hΛ v hv
  set Λ := Lam d Lr f ξ
  set r := Λ ^ (-(2 / 5 : ℝ))
  set b := bsd d Lr f ξ
  have hBb : ∀ e ∈ S, |b e| ≤ B := fun e he => by rw [hb]; exact hB e he
  have h1 : Dk d S b 1 = 0 := by
    unfold Dk
    rw [hb]
    simp only [pow_one]
    rw [← hsum.1]
    simp only [mul_comm, sub_self, S, q]
  have h2 : Dk d S b 2 = -aCrit d q f ξ := by
    unfold Dk aCrit
    rw [hb]
    ring
  have hM3 : ‖((Dk d S b 3 / 6 : ℝ) : ℂ)‖ ≤ M' := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    show |Dk d S b 3| / 6 ≤ (|1 / d| ^ 3 + ∑ e ∈ S, B * |e| ^ 3) / 6
    gcongr
    unfold Dk
    refine (abs_sub _ _).trans ?_
    rw [abs_pow]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hBb e he) (by positivity)
  have hM4 : 16 * Mtay4 d S b 2 ≤ M' := by
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    show 16 * Mtay4 d S b 2 ≤
      16 * (|1 / d| ^ 4 * Real.exp (|1 / d| * 2) + ∑ e ∈ S, B * (|e| ^ 4 * Real.exp (|e| * 2)))
    unfold Mtay4
    gcongr with e he
    exact hBb e he
  have hΨc : Continuous fun t : ℝ => Psi d S b ((1 - I) * t) - (Dk d S b 0 : ℂ) := by
    have := (Psi_differentiable d S b).continuous
    fun_prop
  have hG := hC (fun t => Psi d S b ((1 - I) * t) - (Dk d S b 0 : ℂ)) (aCrit d q f ξ)
    ((Dk d S b 3 / 6 : ℝ) : ℂ) v Λ haξ hM3 (hv.trans (le_max_left _ _)) hΛ hΨc
    (fun t ht => (Psi_gauss_form d S b h1 h2 ht).trans
      (mul_le_mul_of_nonneg_right hM4 (by positivity)))
  have hrw : Gn d Lr f ξ v = (1 - I) * cexp (I * Λ * Dk d S b 0) *
      ∫ t in (-r)..r, cexp (I * Λ * (Psi d S b ((1 - I) * t) - (Dk d S b 0 : ℂ)) +
        v * ((1 - I) * t)) := by
    unfold Gn
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    rw [show I * (Λ : ℂ) * Psi d S b ((1 - I) * t) + v * ((1 - I) * t) =
      I * Λ * Dk d S b 0 + (I * Λ * (Psi d S b ((1 - I) * t) - (Dk d S b 0 : ℂ)) +
        v * ((1 - I) * t)) by ring, Complex.exp_add]
    ring
  rw [hrw, ← mul_sub, norm_mul, norm_mul]
  have he : ‖cexp (I * Λ * Dk d S b 0)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hγ : ‖(1 : ℂ) - I‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    norm_num
  rw [he, mul_one]
  calc ‖(1 : ℂ) - I‖ * ‖_‖ ≤ 2 * ‖(∫ t in (-r)..r, cexp (I * Λ * (Psi d S b ((1 - I) * t) -
        (Dk d S b 0 : ℂ)) + v * ((1 - I) * t))) - (Real.sqrt (π / (Λ * aCrit d q f ξ)) : ℂ)‖ :=
        mul_le_mul_of_nonneg_right hγ (norm_nonneg _)
    _ ≤ 2 * (C * Λ ^ (-(3 / 2 : ℝ))) := by gcongr
    _ = 2 * C * Λ ^ (-(3 / 2 : ℝ)) := by ring

end Selberg.GapTwo
