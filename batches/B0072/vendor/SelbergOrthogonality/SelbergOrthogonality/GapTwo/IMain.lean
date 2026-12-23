module

public import SelbergOrthogonality.GapTwo.EBound
public import SelbergOrthogonality.GapTwo.MainTerm
public import SelbergOrthogonality.GapTwo.ISplit

@[expose] public section

noncomputable section
open Real Complex Filter Topology MeasureTheory Set

namespace Selberg.GapTwo

variable {d Lr : ℝ} {f : Phase}

def L0 (d Lr : ℝ) (f : Phase) : ℝ := -Lr + Real.log (C₀ d (Real.exp (-Lr)) f)

theorem Dex_sub_one_pos (hf : f.Good d) : 0 < Dex d f - 1 := by
  have h : 0 < d * f.lexp - 1 := by linarith [hf.2.1]
  unfold Dex
  rw [div_sub_one h.ne', show d * f.lexp - (d * f.lexp - 1) = 1 by ring]
  positivity

theorem ev_Lsd (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) :
    ∀ᶠ ξ in atTop, 1 ≤ ξ ∧ |ell1 d (Real.exp (-Lr)) f ξ| ≤ 1 ∧
      Lsd d Lr f ξ = L0 d Lr f + (Dex d f - 1) * Real.log ξ + ell1 d (Real.exp (-Lr)) f ξ := by
  have hq : 0 < Real.exp (-Lr) := Real.exp_pos _
  have hd0 : 0 < d := by linarith
  have hC := C₀_pos hq hd0 hf
  obtain ⟨-, hz0⟩ := hasExp_zcrit hq hd hf
  obtain ⟨-, he0⟩ := hasExp_ell1 hq hd hf
  filter_upwards [crit_sum hq hd hf, eventually_ge_atTop 1,
    hz0.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
    he0.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with ξ hsum hξ1 hz he
  have hξ : 0 < ξ := by linarith
  refine ⟨hξ1, ?_, ?_⟩
  · simpa [Metric.mem_closedBall, Real.dist_eq] using he
  have hx1 : 1 ≤ critPt d (Real.exp (-Lr)) f ξ := hsum.2.2.2
  have hx : 0 < critPt d (Real.exp (-Lr)) f ξ := by linarith
  have hz' : 0 < 1 + zcrit d (Real.exp (-Lr)) f ξ := by
    have : -1 < zcrit d (Real.exp (-Lr)) f ξ := hz; linarith
  have hpow : 0 < ξ ^ Dex d f := Real.rpow_pos_of_pos hξ _
  have h1z : 1 + zcrit d (Real.exp (-Lr)) f ξ =
      critPt d (Real.exp (-Lr)) f ξ / (C₀ d (Real.exp (-Lr)) f * ξ ^ Dex d f) := by
    unfold zcrit Dex; ring
  have hx0 : critPt d (Real.exp (-Lr)) f ξ =
      C₀ d (Real.exp (-Lr)) f * ξ ^ Dex d f * (1 + zcrit d (Real.exp (-Lr)) f ξ) := by
    rw [h1z]; field_simp
  have hlogx : Real.log (critPt d (Real.exp (-Lr)) f ξ) =
      Real.log (C₀ d (Real.exp (-Lr)) f) + Dex d f * Real.log ξ + ell1 d (Real.exp (-Lr)) f ξ := by
    rw [hx0, Real.log_mul (by positivity) hz'.ne', Real.log_mul hC.ne' hpow.ne',
      Real.log_rpow hξ, ell1]
  rw [Lsd_eq hξ hx, hlogx, L0]
  ring

def Mn (d Lr : ℝ) (f : Phase) (w : ℂ) (ξ : ℝ) : ℂ :=
  cexp (w * ((Lr : ℂ) - I * π * d / 2 + Real.log ξ)) * cexp (w * Lsd d Lr f ξ)

def cMn (d Lr : ℝ) (w : ℂ) : ℝ := Real.exp (w.re * Lr + w.im * (π * d / 2))

theorem norm_Mn (w : ℂ) (ξ : ℝ) :
    ‖Mn d Lr f w ξ‖ = cMn d Lr w * Real.exp (w.re * Real.log ξ + w.re * Lsd d Lr f ξ) := by
  unfold Mn cMn
  have e : w * ((Lr : ℂ) - I * π * d / 2 + Real.log ξ) =
      w * (((Lr + Real.log ξ : ℝ) : ℂ) + ((-(π * d / 2) : ℝ) : ℂ) * I) := by push_cast; ring
  rw [e, norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

def Gm (d Lr : ℝ) (f : Phase) (ξ : ℝ) : ℂ :=
  (1 - I) * cexp (I * Lam d Lr f ξ * Dk d f.support (bsd d Lr f ξ) 0) *
    (Real.sqrt (π / (Lam d Lr f ξ * aCrit d (Real.exp (-Lr)) f ξ)) : ℂ)

def MTn (d Lr : ℝ) (f : Phase) (w : ℂ) (ξ : ℝ) (u : ℂ) : ℂ :=
  Mn d Lr f w ξ * (Complex.Gamma u * cexp (-u * (f.lexp * Lsd d Lr f ξ)) * Gm d Lr f ξ)

theorem MT_eq_MTn (σ₀ : ℝ) (w : ℂ) (ξ : ℝ) (u : ℂ) :
    MT d Lr σ₀ f w ξ u = cexp ((σ₀ - 1) * Real.log ξ) * MTn d Lr f w ξ u := by
  unfold MT MTn Mn Gm
  ring

def XI (d Lr : ℝ) (f : Phase) (α : ℂ) (σ : ℝ) (n : ℕ) (u : ℂ) : ℂ :=
  ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * RayInt f X ((Lr : ℂ) - I * π * d / 2) α d σ n (psiX f X)

theorem xm_integrable {h : ℝ → ℂ} {B : ℝ} (hm : AEStronglyMeasurable h (volume.restrict (Ioi 1)))
    (hB : ∀ X, 1 ≤ X → ‖h X‖ ≤ B) {u : ℂ} (hu : 0 < u.re) :
    Integrable (fun X : ℝ => (X : ℂ) ^ (-u - 1) * h X) (volume.restrict (Ioi (1:ℝ))) := by
  have hint : IntegrableOn (fun X : ℝ => X ^ (-u.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine Integrable.mono' (hint.const_mul B)
    (((Complex.measurable_ofReal.pow_const _).aestronglyMeasurable).mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
  have hX0 : (0:ℝ) < X := lt_trans one_pos hX
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0, mul_comm]
  have : (-u - 1).re = -u.re - 1 := by simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (hB X (le_of_lt hX)) (by positivity)

theorem gamma_patch_bound {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ G : ℝ, ∀ u : ℂ, ‖u‖ ≤ M → m ≤ u.re → ‖Complex.Gamma u‖ ≤ G := by
  have hK : IsCompact {u : ℂ | ‖u‖ ≤ M ∧ m ≤ u.re} := by
    have : {u : ℂ | ‖u‖ ≤ M ∧ m ≤ u.re} = Metric.closedBall 0 M ∩ {u | m ≤ u.re} := by
      ext u; simp [Metric.mem_closedBall]
    rw [this]
    exact (isCompact_closedBall 0 M).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hc : ContinuousOn Complex.Gamma {u : ℂ | ‖u‖ ≤ M ∧ m ≤ u.re} := by
    intro u hu
    refine (Complex.differentiableAt_Gamma u fun k hk => ?_).continuousAt.continuousWithinAt
    have h2 := hu.2
    rw [hk] at h2
    simp only [Complex.neg_re, Complex.natCast_re] at h2
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨G, hG⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨G, fun u h1 h2 => hG u ⟨h1, h2⟩⟩

theorem exp_neg_le_div {y : ℝ} (hy : 0 < y) (k : ℕ) :
    Real.exp (-y) ≤ k.factorial / y ^ k := by
  have h := Real.pow_div_factorial_le_exp (x := y) hy.le k
  have hk : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2 : 1 / Real.exp y ≤ 1 / (y ^ k / k.factorial) :=
    one_div_le_one_div_of_le (by positivity) h
  rw [Real.exp_neg, ← one_div]
  calc 1 / Real.exp y ≤ 1 / (y ^ k / k.factorial) := h2
    _ = k.factorial / y ^ k := by field_simp

theorem sum3_le {Ca Cb Cc a b : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCc : 0 ≤ Cc) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : Ca * a + Cb * a + Cc * b ≤ (Ca + Cb + Cc) * (a + b) := by
  nlinarith [mul_nonneg hCc ha, mul_nonneg (add_nonneg hCa hCb) hb]

theorem xI_err (hd : 1 < d) (hf : f.Good d) (Lr : ℝ) {α : ℂ} {σ : ℝ} (hp0 : 0 < α.re - d * σ)
    (hmeas : ∀ n : ℕ, n ≠ 0 → AEStronglyMeasurable
      (fun X : ℝ => RayInt f X ((Lr : ℂ) - I * π * d / 2) α d σ n (psiX f X))
        (volume.restrict (Ioi (1:ℝ))))
    {m M : ℝ} (hm : 0 < m) :
    ∃ n0 : ℕ, ∃ C : ℝ, ∀ n : ℕ, n0 ≤ n → ∀ u : ℂ, ‖u‖ ≤ M → m ≤ u.re →
      ‖XI d Lr f α σ n u - MTn d Lr f ((α - d * σ) / d) n u‖ ≤
        C * ((n : ℝ) ^ (-f.lowexp) + (n : ℝ) ^ ((α.re - d * σ) / d * Dex d f -
          f.lexp * m * (Dex d f - 1) - 3 * Dex d f / (2 * d))) := by
  have hd0 : 0 < d := by linarith
  have hκ : 0 < f.lexp := hf.lexp_pos
  have hlow : 0 < f.lowexp := hf.lowexp_pos
  have hD1 : 0 < Dex d f - 1 := Dex_sub_one_pos hf
  obtain ⟨n1, K, hK⟩ := rayI_split hd hf Lr hp0
  obtain ⟨CG, hG⟩ := gauss_n hd hf Lr (‖(α - d * σ) / d‖ + f.lexp * M)
  obtain ⟨ME, hME0, hE⟩ := ev_Etail_bound hd hf Lr ((α - d * σ) / d) M
  obtain ⟨Gb, hGb⟩ := gamma_patch_bound hm M
  have hev := (ev_Lsd hd hf Lr).and (hG.and (hE.and ((ev_xm_Eterm hd hf Lr ((α - d * σ) / d)).and
    ((ev_Eterm_int hd hf Lr ((α - d * σ) / d)).and (ev_Eterm_meas hd hf Lr ((α - d * σ) / d))))))
  obtain ⟨n2, hn2⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  set w : ℂ := (α - d * σ) / d with hwdef
  have hwre : w.re = (α.re - d * σ) / d := by simp [w, Complex.div_ofReal_re]
  rw [← hwre]
  set D := Dex d f with hDdef
  set k : ℕ := ⌈(w.re * D + f.lowexp) / (f.lexp * (D - 1))⌉₊ with hkdef
  have hk : w.re * D + f.lowexp ≤ k * (f.lexp * (D - 1)) := by
    have := Nat.le_ceil ((w.re * D + f.lowexp) / (f.lexp * (D - 1)))
    rwa [div_le_iff₀ (by positivity)] at this
  set Λ0 := |L0 d Lr f| + 1 with hΛ0
  set cmax := |w.re| + f.lexp * M + 3 / (2 * d) with hcmax
  set Gb' := max Gb 0
  set CG' := max CG 0
  set Ca := |K| / m
  set Cb := cMn d Lr w * ME * (k.factorial * 12 ^ k) * Real.exp (|w.re - k * f.lexp| * Λ0)
  set Cc := cMn d Lr w * Gb' * CG' * Real.exp (-(3 * Lr / (2 * d))) * Real.exp (cmax * Λ0)
  have hcM : 0 < cMn d Lr w := Real.exp_pos _
  have hCa : 0 ≤ Ca := by positivity
  have hCb : 0 ≤ Cb := by positivity
  have hCc : 0 ≤ Cc := by positivity
  refine ⟨max n1 n2, Ca + Cb + Cc, fun n hn u hu hmu => ?_⟩
  have hn1 : n1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2' : n2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨⟨hx1, he1, hL⟩, hGn, hEt, hxm, hint, hEm⟩ := hn2 n hn2'
  have hx0 : (0:ℝ) < n := by linarith
  have hu0 : 0 < u.re := lt_of_lt_of_le hm hmu
  have hur : |u.re| ≤ M := (Complex.abs_re_le_norm u).trans hu
  have hlx : 0 ≤ Real.log n := Real.log_nonneg hx1
  set L := Lsd d Lr f n with hLdef
  set e1 := ell1 d (Real.exp (-Lr)) f n
  set lx := Real.log (n : ℝ) with hlxdef
  set h : ℝ → ℂ := fun X => RayInt f X ((Lr : ℂ) - I * π * d / 2) α d σ n (psiX f X) -
    Mn d Lr f w n * Eterm d Lr f X w n with hhdef
  have hn0 : n ≠ 0 := by
    have : (1:ℕ) ≤ n := by exact_mod_cast hx1
    omega
  have hhm : AEStronglyMeasurable h (volume.restrict (Ioi (1:ℝ))) :=
    (hmeas n hn0).sub (hEm.const_mul _)
  have hhB : ∀ X : ℝ, 1 ≤ X → ‖h X‖ ≤ K * (n : ℝ) ^ (-f.lowexp) := by
    intro X hX
    have e : h X = RayInt f X ((Lr : ℂ) - I * π * d / 2) α d σ n (psiX f X) -
        cexp (w * ((Lr : ℂ) - I * π * d / 2 + Real.log n)) *
          (cexp (w * Lsd d Lr f n) * Eterm d Lr f X w n) := by
      simp only [h, Mn]; ring
    rw [e]
    exact hK n hn1 X hX
  have hIh := xm_integrable hhm hhB hu0
  have hIE := hint u hu0
  have hsplit : XI d Lr f α σ n u = (∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * h X) +
      Mn d Lr f w n * ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * Eterm d Lr f X w n := by
    rw [← integral_const_mul, ← integral_add hIh (hIE.const_mul _)]
    unfold XI
    congr 1
    funext X
    simp only [h]
    ring
  have hdiff : XI d Lr f α σ n u - MTn d Lr f w n u =
      (∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * h X) - Mn d Lr f w n * Etail d Lr f w n u +
        Mn d Lr f w n * (Complex.Gamma u * cexp (-u * (f.lexp * L)) *
          (Gn d Lr f n (w - f.lexp * u) - Gm d Lr f n)) := by
    rw [hsplit, hxm u hu0]
    unfold MTn
    ring
  have hA : ‖∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * h X‖ ≤ Ca * (n : ℝ) ^ (-f.lowexp) := by
    have hb := xmellin_bound hhm hhB hu0
    have hp : 0 ≤ (n : ℝ) ^ (-f.lowexp) := by positivity
    calc _ ≤ K * (n : ℝ) ^ (-f.lowexp) / u.re := hb
      _ ≤ |K| * (n : ℝ) ^ (-f.lowexp) / u.re := by
          gcongr; exact le_abs_self K
      _ ≤ |K| * (n : ℝ) ^ (-f.lowexp) / m := by
          gcongr
      _ = Ca * (n : ℝ) ^ (-f.lowexp) := by ring
  have hMn := norm_Mn (d := d) (Lr := Lr) (f := f) w n
  have hrpow : ∀ y : ℝ, (n : ℝ) ^ y = Real.exp (lx * y) := fun y => Real.rpow_def_of_pos hx0 y
  have hB : ‖Mn d Lr f w n * Etail d Lr f w n u‖ ≤ Cb * (n : ℝ) ^ (-f.lowexp) := by
    have hY : 0 < Yv d Lr f n / 12 := by unfold Yv; positivity
    have hEx := exp_neg_le_div hY k
    have hYk : (Yv d Lr f n / 12) ^ k = Real.exp (k * (f.lexp * L)) / 12 ^ k := by
      rw [div_pow, Yv, ← Real.exp_nat_mul]
    rw [hYk] at hEx
    have hEx' : Real.exp (-(Yv d Lr f n / 12)) ≤
        (k.factorial * 12 ^ k) * Real.exp (-(k * (f.lexp * L))) := by
      refine hEx.trans (le_of_eq ?_)
      rw [Real.exp_neg]
      field_simp
    have hexp : w.re * lx + w.re * L + -(k * (f.lexp * L)) ≤ |w.re - k * f.lexp| * Λ0 + lx * (-f.lowexp) := by
      have h1 : (w.re - k * f.lexp) * (L0 d Lr f + e1) ≤ |w.re - k * f.lexp| * Λ0 := by
        calc _ ≤ |(w.re - k * f.lexp) * (L0 d Lr f + e1)| := le_abs_self _
          _ = |w.re - k * f.lexp| * |L0 d Lr f + e1| := abs_mul _ _
          _ ≤ |w.re - k * f.lexp| * Λ0 := by
              gcongr
              exact (abs_add_le _ _).trans (by linarith)
      have h2 : (w.re + (w.re - k * f.lexp) * (D - 1)) * lx ≤ (-f.lowexp) * lx := by
        apply mul_le_mul_of_nonneg_right _ hlx
        have : w.re + (w.re - k * f.lexp) * (D - 1) = w.re * D - k * (f.lexp * (D - 1)) := by ring
        rw [this]; linarith
      have e : w.re * lx + w.re * L + -(k * (f.lexp * L)) =
          (w.re - k * f.lexp) * (L0 d Lr f + e1) + (w.re + (w.re - k * f.lexp) * (D - 1)) * lx := by
        rw [hL]; ring
      rw [e]; linarith
    rw [norm_mul, hMn]
    calc cMn d Lr w * Real.exp (w.re * lx + w.re * L) * ‖Etail d Lr f w n u‖
        ≤ cMn d Lr w * Real.exp (w.re * lx + w.re * L) * (ME * Real.exp (-(Yv d Lr f n / 12))) := by
          gcongr
          exact hEt u (le_trans (le_abs_self _) hur)
      _ ≤ cMn d Lr w * Real.exp (w.re * lx + w.re * L) *
          (ME * ((k.factorial * 12 ^ k) * Real.exp (-(k * (f.lexp * L))))) := by gcongr
      _ = cMn d Lr w * ME * (k.factorial * 12 ^ k) *
          Real.exp (w.re * lx + w.re * L + -(k * (f.lexp * L))) := by
          rw [Real.exp_add (w.re * lx + w.re * L)]; ring
      _ ≤ cMn d Lr w * ME * (k.factorial * 12 ^ k) *
          Real.exp (|w.re - k * f.lexp| * Λ0 + lx * (-f.lowexp)) := by gcongr
      _ = Cb * (n : ℝ) ^ (-f.lowexp) := by
          rw [hrpow, Real.exp_add]; ring
  have hC3 : ‖Mn d Lr f w n * (Complex.Gamma u * cexp (-u * (f.lexp * L)) *
      (Gn d Lr f n (w - f.lexp * u) - Gm d Lr f n))‖ ≤
        Cc * (n : ℝ) ^ (w.re * D - f.lexp * m * (D - 1) - 3 * D / (2 * d)) := by
    have hv : ‖w - f.lexp * u‖ ≤ ‖w‖ + f.lexp * M := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
      gcongr
    have hG1 : ‖Gn d Lr f n (w - f.lexp * u) - Gm d Lr f n‖ ≤ CG' * Lam d Lr f n ^ (-(3 / 2 : ℝ)) :=
      (hGn _ hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
        have := Lam_pos d Lr f n; positivity))
    have hΓ : ‖Complex.Gamma u‖ ≤ Gb' := (hGb u hu hmu).trans (le_max_left _ _)
    have hce : ‖cexp (-u * (f.lexp * L))‖ = Real.exp (-(u.re * (f.lexp * L))) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
    have hLam : Lam d Lr f n ^ (-(3 / 2 : ℝ)) =
        Real.exp (((Lr + lx) / d + 1 / d * L) * (-(3 / 2 : ℝ))) := by
      rw [Lam, ← Real.exp_add, ← Real.exp_mul]
    have habs : |w.re - u.re * f.lexp - 3 / (2 * d)| ≤ cmax := by
      have h1 : |u.re * f.lexp| ≤ f.lexp * M := by
        rw [abs_mul, abs_of_pos hκ, mul_comm]; gcongr
      have h2 : |3 / (2 * d)| = 3 / (2 * d) := abs_of_pos (by positivity)
      calc _ ≤ |w.re - u.re * f.lexp| + |3 / (2 * d)| := abs_sub _ _
        _ ≤ |w.re| + |u.re * f.lexp| + |3 / (2 * d)| := by gcongr; exact abs_sub _ _
        _ ≤ _ := by rw [h2]; linarith
    have hexp : w.re * lx + w.re * L + -(u.re * (f.lexp * L)) +
        ((Lr + lx) / d + 1 / d * L) * (-(3 / 2 : ℝ)) ≤
        -(3 * Lr / (2 * d)) + cmax * Λ0 + lx * (w.re * D - f.lexp * m * (D - 1) - 3 * D / (2 * d)) := by
      set c := w.re - u.re * f.lexp - 3 / (2 * d) with hc
      have h1 : c * (L0 d Lr f + e1) ≤ cmax * Λ0 := by
        calc _ ≤ |c * (L0 d Lr f + e1)| := le_abs_self _
          _ = |c| * |L0 d Lr f + e1| := abs_mul _ _
          _ ≤ cmax * Λ0 :=
              mul_le_mul habs ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
                ((abs_nonneg _).trans habs)
      have h2 : c * (D - 1) * lx ≤ (w.re - m * f.lexp - 3 / (2 * d)) * (D - 1) * lx := by
        apply mul_le_mul_of_nonneg_right _ hlx
        apply mul_le_mul_of_nonneg_right _ hD1.le
        have : m * f.lexp ≤ u.re * f.lexp := mul_le_mul_of_nonneg_right hmu hκ.le
        linarith
      have e : w.re * lx + w.re * L + -(u.re * (f.lexp * L)) +
          ((Lr + lx) / d + 1 / d * L) * (-(3 / 2 : ℝ)) =
          -(3 * Lr / (2 * d)) + c * (L0 d Lr f + e1) + c * (D - 1) * lx +
            (w.re - 3 / (2 * d)) * lx := by
        rw [hL, hc]; ring
      have e2 : lx * (w.re * D - f.lexp * m * (D - 1) - 3 * D / (2 * d)) =
          (w.re - m * f.lexp - 3 / (2 * d)) * (D - 1) * lx + (w.re - 3 / (2 * d)) * lx := by ring
      rw [e, e2]; linarith
    rw [norm_mul, norm_mul, norm_mul, hMn, hce]
    calc cMn d Lr w * Real.exp (w.re * lx + w.re * L) *
          (‖Complex.Gamma u‖ * Real.exp (-(u.re * (f.lexp * L))) *
            ‖Gn d Lr f n (w - f.lexp * u) - Gm d Lr f n‖)
        ≤ cMn d Lr w * Real.exp (w.re * lx + w.re * L) *
          (Gb' * Real.exp (-(u.re * (f.lexp * L))) * (CG' * Lam d Lr f n ^ (-(3 / 2 : ℝ)))) := by
          gcongr
      _ = cMn d Lr w * Gb' * CG' * Real.exp (w.re * lx + w.re * L + -(u.re * (f.lexp * L)) +
            ((Lr + lx) / d + 1 / d * L) * (-(3 / 2 : ℝ))) := by
          rw [hLam, Real.exp_add (w.re * lx + w.re * L + -(u.re * (f.lexp * L))),
            Real.exp_add (w.re * lx + w.re * L)]
          ring
      _ ≤ cMn d Lr w * Gb' * CG' * Real.exp (-(3 * Lr / (2 * d)) + cmax * Λ0 +
            lx * (w.re * D - f.lexp * m * (D - 1) - 3 * D / (2 * d))) := by
          gcongr
      _ = Cc * (n : ℝ) ^ (w.re * D - f.lexp * m * (D - 1) - 3 * D / (2 * d)) := by
          rw [hrpow, Real.exp_add, Real.exp_add]; ring
  rw [hdiff]
  calc _ ≤ ‖(∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * h X) - Mn d Lr f w n * Etail d Lr f w n u‖ +
        ‖Mn d Lr f w n * (Complex.Gamma u * cexp (-u * (f.lexp * L)) *
          (Gn d Lr f n (w - f.lexp * u) - Gm d Lr f n))‖ := norm_add_le _ _
    _ ≤ (‖∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * h X‖ + ‖Mn d Lr f w n * Etail d Lr f w n u‖) +
        ‖Mn d Lr f w n * (Complex.Gamma u * cexp (-u * (f.lexp * L)) *
          (Gn d Lr f n (w - f.lexp * u) - Gm d Lr f n))‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (Ca * (n : ℝ) ^ (-f.lowexp) + Cb * (n : ℝ) ^ (-f.lowexp)) +
        Cc * (n : ℝ) ^ (w.re * D - f.lexp * m * (D - 1) - 3 * D / (2 * d)) := by gcongr
    _ ≤ _ := sum3_le hCa hCb hCc (by positivity) (by positivity)

end Selberg.GapTwo
