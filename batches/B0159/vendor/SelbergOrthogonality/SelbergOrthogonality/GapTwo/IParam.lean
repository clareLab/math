module

public import SelbergOrthogonality.GapTwo.Iterm

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo

theorem abs_le_mass (f : Phase) (e : ℝ) : |f e| ≤ f.mass := by
  by_cases he : e ∈ f.support
  · unfold Phase.mass Finsupp.sum
    exact Finset.single_le_sum (f := fun e => |f e|) (fun _ _ => abs_nonneg _) he
  · rw [Finsupp.notMem_support_iff.mp he, abs_zero]
    exact f.mass_nonneg

theorem ev_decay {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (a : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ a * Real.exp (-(c * x ^ p)) ≤ 1 := by
  obtain ⟨R, -, hR⟩ := large_decay (a := a) (C := 1) (ε := 1) (d := 1 / p) hc (by positivity)
    zero_le_one one_pos
  filter_upwards [eventually_ge_atTop R] with x hx
  have := hR x hx
  rwa [one_div_one_div, one_mul] at this

def Lsd (d Lr : ℝ) (f : Phase) (n : ℝ) : ℝ :=
  Real.log (Real.exp (-Lr) * critPt d (Real.exp (-Lr)) f n / n)

def Lam (d Lr : ℝ) (f : Phase) (n : ℝ) : ℝ :=
  Real.exp ((Lr + Real.log n) / d) * Real.exp (1 / d * Lsd d Lr f n)

theorem Lsd_eq {d Lr : ℝ} {f : Phase} {n : ℝ} (hn : 0 < n)
    (hx : 0 < critPt d (Real.exp (-Lr)) f n) :
    Lsd d Lr f n = -Lr + Real.log (critPt d (Real.exp (-Lr)) f n) - Real.log n := by
  unfold Lsd
  rw [Real.log_div (by positivity) hn.ne', Real.log_mul (by positivity) hx.ne', Real.log_exp]

theorem Lam_eq {d Lr : ℝ} {f : Phase} {n : ℝ} (hn : 0 < n)
    (hx : 0 < critPt d (Real.exp (-Lr)) f n) :
    Lam d Lr f n = critPt d (Real.exp (-Lr)) f n ^ (1 / d) := by
  unfold Lam
  rw [Lsd_eq hn hx, ← Real.exp_add, Real.rpow_def_of_pos hx]
  congr 1
  ring

theorem Lam_pos (d Lr : ℝ) (f : Phase) (n : ℝ) : 0 < Lam d Lr f n := by
  unfold Lam; positivity

theorem exp_mul_Lsd {d Lr : ℝ} {f : Phase} {n : ℝ} (hn : 0 < n)
    (hx : 0 < critPt d (Real.exp (-Lr)) f n) (e : ℝ) :
    Real.exp (e * Lsd d Lr f n) =
      Real.exp (-Lr) ^ e * critPt d (Real.exp (-Lr)) f n ^ e * n ^ (-e) := by
  unfold Lsd
  rw [mul_comm, ← Real.rpow_def_of_pos (by positivity), Real.div_rpow (by positivity) hn.le,
    Real.mul_rpow (Real.exp_pos _).le hx.le, Real.rpow_neg hn.le]
  ring

theorem bsd_eq {d Lr : ℝ} {f : Phase} (hd : 1 < d) (hf : f.Good d) {n : ℝ} (hn : 0 < n)
    (hx : 0 < critPt d (Real.exp (-Lr)) f n) (e : ℝ) :
    2 * π * f e * Real.exp (e * Lsd d Lr f n) / Lam d Lr f n = bc d (Real.exp (-Lr)) f n e := by
  rw [bc_eq_unscaled hd hf hn hx (Real.exp_pos _) e, Lam_eq hn hx, exp_mul_Lsd hn hx,
    Real.rpow_sub hx]
  have : 0 < critPt d (Real.exp (-Lr)) f n ^ (1 / d) := by positivity
  field_simp

theorem Lam_exp_neg (d Lr : ℝ) (f : Phase) (n : ℝ) :
    Lam d Lr f n * Real.exp (1 / d * -Lsd d Lr f n) = Real.exp ((Lr + Real.log n) / d) := by
  unfold Lam
  rw [mul_assoc, ← Real.exp_add]
  simp

theorem exp_Kr {d Lr : ℝ} (hd : 0 < d) {n : ℝ} (hn : 0 < n) :
    Real.exp ((Lr + Real.log n) / d) = Real.exp (Lr / d) * n ^ (1 / d) := by
  rw [Real.rpow_def_of_pos hn, ← Real.exp_add]
  congr 1
  field_simp

theorem norm_pref {d Lr : ℝ} {f : Phase} {n : ℕ} (hn : n ≠ 0)
    (hx : 0 < critPt d (Real.exp (-Lr)) f n) (w : ℂ) :
    ‖cexp (w * ((Lr : ℂ) - I * π * d / 2 + Real.log n)) * cexp (w * Lsd d Lr f n)‖ =
      critPt d (Real.exp (-Lr)) f n ^ w.re * Real.exp (w.im * (π * d / 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, Real.rpow_def_of_pos hx,
    ← Real.exp_add, Lsd_eq hn' hx]
  congr 1
  simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
    Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

theorem h1_psiX {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 1 ≤ X) {φ : ℝ}
    (hφκ : f.lexp * φ ≤ 1 / 2) (L : ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ∀ θ ∈ Icc (-φ) (psiX f X), Real.exp (f.lexp * L) * (1 / (2 * X)) ≤
      Real.exp (f.lexp * L) / X * Real.cos (f.lexp * θ) -
        Λ * (2 * π * f f.lexp * Real.exp (f.lexp * L) / Λ) * Real.sin (f.lexp * θ) := by
  intro θ hθ
  set κ := f.lexp
  have hκ : 0 < κ := hf.lexp_pos
  have hm := f.mass_nonneg
  have hlead : 0 < f κ := hf.lead_pos
  have hfm : f κ ≤ f.mass := (le_abs_self _).trans (abs_le_mass f κ)
  have hX0 : 0 < X := by linarith
  set P := 1 + 8 * π * f.mass * X
  have hP : 0 < P := by positivity
  have hψ : psiX f X ≤ 1 / (2 * κ * P) := min_le_right _ _
  have hκψ : κ * psiX f X ≤ 1 / (2 * P) := by
    calc κ * psiX f X ≤ κ * (1 / (2 * κ * P)) := mul_le_mul_of_nonneg_left hψ hκ.le
      _ = 1 / (2 * P) := by field_simp
  have hP2 : 1 / (2 * P) ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : 0 ≤ 8 * π * f.mass * X := by positivity
    linarith
  have hκθ1 : κ * θ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hθ.2 hκ.le).trans (hκψ.trans hP2)
  have hκθ2 : -(1 / 2) ≤ κ * θ := by nlinarith [hθ.1]
  have hcos : 7 / 8 ≤ Real.cos (κ * θ) := by
    have := Real.one_sub_sq_div_two_le_cos (x := κ * θ)
    nlinarith
  rw [show Λ * (2 * π * f κ * Real.exp (κ * L) / Λ) = Real.exp (κ * L) * (2 * π * f κ) by
    field_simp]
  set Y := Real.exp (κ * L)
  have hY : 0 < Y := Real.exp_pos _
  suffices h : 1 / (2 * X) ≤ Real.cos (κ * θ) / X - 2 * π * f κ * Real.sin (κ * θ) by
    calc Y * (1 / (2 * X)) ≤ Y * (Real.cos (κ * θ) / X - 2 * π * f κ * Real.sin (κ * θ)) :=
          mul_le_mul_of_nonneg_left h hY.le
      _ = _ := by ring
  have hcX : 7 / 8 / X ≤ Real.cos (κ * θ) / X := div_le_div_of_nonneg_right hcos hX0.le
  rcases le_or_gt θ 0 with h0 | h0
  · have hs : Real.sin (κ * θ) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by linarith [Real.pi_gt_three])
    have : 0 ≤ -(2 * π * f κ * Real.sin (κ * θ)) := by
      have : 0 ≤ 2 * π * f κ := by positivity
      nlinarith
    have h78 : 1 / (2 * X) ≤ 7 / 8 / X := by
      rw [div_le_div_iff₀ (by positivity) hX0]; nlinarith
    linarith
  · have hs : Real.sin (κ * θ) ≤ 1 / (2 * P) :=
      (Real.sin_le (by positivity)).trans ((mul_le_mul_of_nonneg_left hθ.2 hκ.le).trans hκψ)
    have hs2 : 2 * π * f κ * Real.sin (κ * θ) ≤ 2 * π * f.mass * (1 / (2 * P)) := by
      rcases le_or_gt (Real.sin (κ * θ)) 0 with hs0 | hs0
      · have : 0 ≤ 2 * π * f.mass * (1 / (2 * P)) := by positivity
        have : 2 * π * f κ * Real.sin (κ * θ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hs0
        linarith
      · calc 2 * π * f κ * Real.sin (κ * θ) ≤ 2 * π * f.mass * Real.sin (κ * θ) := by gcongr
          _ ≤ 2 * π * f.mass * (1 / (2 * P)) := by gcongr
    have hs3 : 2 * π * f.mass * (1 / (2 * P)) ≤ 1 / (8 * X) := by
      rw [show 2 * π * f.mass * (1 / (2 * P)) = π * f.mass / P by field_simp,
        div_le_div_iff₀ hP (by positivity)]
      simp only [P]
      nlinarith
    have h68 : 1 / (2 * X) ≤ 7 / 8 / X - 1 / (8 * X) := by
      rw [show 7 / 8 / X - 1 / (8 * X) = 3 / 4 / X by field_simp; ring,
        div_le_div_iff₀ (by positivity) hX0]
      nlinarith
    linarith

theorem h2_psiX {d : ℝ} (hd : 1 < d) {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {φ : ℝ}
    (hφ : 0 < φ) (hφ1 : φ ≤ 1) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∀ θ ∈ Icc (min (psiX f X) φ) (max (psiX f X) φ),
      Λ * Real.sin (1 / d * min (psiX f X) φ) ≤ Λ * Real.sin (1 / d * θ) := by
  intro θ hθ
  have hψ := psiX_pos hf hX
  have hm : 0 < min (psiX f X) φ := lt_min hψ hφ
  have hM : max (psiX f X) φ ≤ 1 := max_le (psiX_le_one f X) hφ1
  have hd0 : 0 < d := by linarith
  refine mul_le_mul_of_nonneg_left (sin_mono_small (by positivity)
    (mul_le_mul_of_nonneg_left hθ.1 (by positivity)) ?_) hΛ
  calc 1 / d * θ ≤ 1 * 1 := mul_le_mul (by rw [div_le_one hd0]; linarith) (hθ.2.trans hM)
        (by linarith [hθ.1]) zero_le_one
    _ = 1 := one_mul 1

theorem negDk2_ge {d κ : ℝ} {S : Finset ℝ} (hκS : κ ∈ S) (b : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hκ : 0 < κ) (hd : 0 < d) (hlead : |b κ - 1 / (d * κ)| ≤ τ) (hall : ∀ e ∈ S, e ≠ κ → |b e| ≤ τ) :
    (d * κ - 1) / d ^ 2 - τ * ∑ e ∈ S, e ^ 2 ≤ -Dk d S b 2 := by
  unfold Dk
  rw [← Finset.add_sum_erase S _ hκS, ← Finset.add_sum_erase S _ hκS]
  have h1 : (1 / (d * κ) - τ) * κ ^ 2 ≤ b κ * κ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hlead).1]) (by positivity)
  have h2 : -(τ * ∑ e ∈ S.erase κ, e ^ 2) ≤ ∑ e ∈ S.erase κ, b e * e ^ 2 := by
    rw [← neg_le_neg_iff, neg_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have := hall e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)
    have he2 : 0 ≤ e ^ 2 := sq_nonneg e
    nlinarith [neg_abs_le (b e)]
  have h3 : 0 ≤ τ * ∑ e ∈ S.erase κ, e ^ 2 := mul_nonneg hτ (Finset.sum_nonneg fun e _ => sq_nonneg e)
  have h4 : (d * κ - 1) / d ^ 2 = (1 / (d * κ)) * κ ^ 2 - (1 / d) ^ 2 := by
    field_simp
  rw [h4]
  nlinarith

theorem Mtay_le {d : ℝ} {S : Finset ℝ} {b : ℝ → ℝ} {B R : ℝ} (hb : ∀ e ∈ S, |b e| ≤ B)
    (hR : R ≤ 2) :
    Mtay d S b R ≤ |1 / d| ^ 3 * Real.exp (|1 / d| * 2) +
      ∑ e ∈ S, B * (|e| ^ 3 * Real.exp (|e| * 2)) := by
  unfold Mtay
  gcongr with e he
  all_goals first | exact hb e he | exact (abs_nonneg _).trans (hb e he)

theorem hlow_eq (d Lr : ℝ) (f : Phase) (n e : ℝ) :
    |2 * π * f e * Real.exp (e * Lsd d Lr f n) / Lam d Lr f n| *
        Real.exp ((e - 1 / d) * -Lsd d Lr f n) =
      2 * π * |f e| / Real.exp ((Lr + Real.log n) / d) := by
  unfold Lam
  set L := Lsd d Lr f n
  have hΛ : 0 < Real.exp ((Lr + Real.log n) / d) * Real.exp (1 / d * L) := by positivity
  rw [abs_div, abs_of_pos hΛ, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π),
    abs_of_pos (Real.exp_pos (e * L))]
  have h : Real.exp (e * L) * Real.exp ((e - 1 / d) * -L) = Real.exp (1 / d * L) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [div_mul_eq_mul_div, mul_assoc (2 * π * |f e|), h,
    mul_div_mul_right _ _ (Real.exp_pos _).ne']

theorem x0_eq {d q : ℝ} {f : Phase} {ξ : ℝ} (hξ : 0 < ξ) :
    critPt d q f ξ = ycr d q f ξ * ξ ^ (d * f.lexp / (d * f.lexp - 1)) := by
  unfold ycr epsX
  rw [← Real.rpow_mul hξ.le, mul_assoc, ← Real.rpow_add hξ]
  have : -(1 / (d * f.lexp - 1)) * (d * f.lexp) + d * f.lexp / (d * f.lexp - 1) = 0 := by ring
  rw [this, Real.rpow_zero, mul_one]

theorem ev_x0 {d q : ℝ} {f : Phase} (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    ∀ᶠ ξ in atTop, C₀ d q f / 2 * ξ ^ (d * f.lexp / (d * f.lexp - 1)) ≤ critPt d q f ξ ∧
      C₀ d q f / 2 * ξ ≤ critPt d q f ξ ∧ 1 ≤ critPt d q f ξ ∧
      q * (C₀ d q f / 2) * ξ ^ (1 / (d * f.lexp - 1)) ≤ q * critPt d q f ξ / ξ := by
  have hdk : 1 < d * f.lexp := hf.2.1
  have hC := C₀_pos hq (by linarith) hf
  filter_upwards [crit_sum hq hd hf, eventually_ge_atTop 1] with ξ h hξ
  obtain ⟨-, hlo, -, h1⟩ := h
  have hξ0 : 0 < ξ := by linarith
  have hD : 1 ≤ d * f.lexp / (d * f.lexp - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hx := x0_eq (d := d) (q := q) (f := f) hξ0
  have h0 : C₀ d q f / 2 * ξ ^ (d * f.lexp / (d * f.lexp - 1)) ≤ critPt d q f ξ := by
    rw [hx]; exact mul_le_mul_of_nonneg_right hlo.le (by positivity)
  refine ⟨h0, (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hξ hD)
    (by positivity)).trans h0, h1, ?_⟩
  rw [le_div_iff₀ hξ0]
  have : ξ ^ (1 / (d * f.lexp - 1)) * ξ = ξ ^ (d * f.lexp / (d * f.lexp - 1)) := by
    rw [← Real.rpow_add_one hξ0.ne']; congr 1; field_simp; ring
  calc q * (C₀ d q f / 2) * ξ ^ (1 / (d * f.lexp - 1)) * ξ =
      q * (C₀ d q f / 2 * ξ ^ (d * f.lexp / (d * f.lexp - 1))) := by rw [← this]; ring
    _ ≤ q * critPt d q f ξ := mul_le_mul_of_nonneg_left h0 hq.le

theorem termA_id {d Lr : ℝ} (hd : d ≠ 0) {f : Phase} {n : ℝ} (hn : 0 < n)
    (hx : 0 < critPt d (Real.exp (-Lr)) f n) (wr l : ℝ) :
    critPt d (Real.exp (-Lr)) f n ^ wr * Real.exp (l * Lsd d Lr f n) *
        Lam d Lr f n ^ (-((wr + l) / (1 / d))) = Real.exp (-Lr) ^ l * n ^ (-l) := by
  rw [exp_mul_Lsd hn hx, Lam_eq hn hx, ← Real.rpow_mul hx.le]
  have h : 1 / d * (-((wr + l) / (1 / d))) = -(wr + l) := by field_simp
  rw [h, Real.rpow_neg hx.le, Real.rpow_add hx]
  have h1 : 0 < critPt d (Real.exp (-Lr)) f n ^ wr := by positivity
  have h2 : 0 < critPt d (Real.exp (-Lr)) f n ^ l := by positivity
  field_simp

theorem termB_id {d Lr : ℝ} (hd : d ≠ 0) {f : Phase} {n : ℝ} (hn : 0 < n)
    (hx : 0 < critPt d (Real.exp (-Lr)) f n) (wr : ℝ) :
    critPt d (Real.exp (-Lr)) f n ^ wr * Lam d Lr f n ^ (-(wr / (1 / d))) = 1 := by
  rw [Lam_eq hn hx, ← Real.rpow_mul hx.le]
  have h : 1 / d * (-(wr / (1 / d))) = -wr := by field_simp
  rw [h, Real.rpow_neg hx.le]
  have h1 : 0 < critPt d (Real.exp (-Lr)) f n ^ wr := by positivity
  field_simp

theorem x0_eq_Lam {d Lr : ℝ} (hd : d ≠ 0) {f : Phase} {n : ℝ} (hn : 0 < n)
    (hx : 0 < critPt d (Real.exp (-Lr)) f n) (r : ℝ) :
    critPt d (Real.exp (-Lr)) f n ^ r = Lam d Lr f n ^ (d * r) := by
  rw [Lam_eq hn hx, ← Real.rpow_mul hx.le]
  congr 1
  field_simp

theorem termD_id {Λ : ℝ} (hΛ : 0 < Λ) (a : ℝ) :
    Λ * (a / 2) * (Λ ^ (-(2 / 5 : ℝ))) ^ 2 = a / 2 * Λ ^ (1 / 5 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ.le]
  have : Λ * Λ ^ (-(2 / 5 : ℝ) * ((2 : ℕ) : ℝ)) = Λ ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_one_add' hΛ.le (by norm_num)]
    norm_num
  rw [← this]
  ring

end Selberg.GapTwo
