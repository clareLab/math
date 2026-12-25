module

public import SelbergOrthogonality.OffLine.Signed
public import SelbergOrthogonality.OffLine.FourierDecay
public import SelbergOrthogonality.OffLine.Moments
public import SelbergOrthogonality.OscillationStrip
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

open Finset MeasureTheory Real Set Filter

namespace Selberg

theorem logAmplitude_smooth {ψ : ℝ → ℝ} (hψ : ∀ n : ℕ, ContDiff ℝ n ψ)
    (hsupp : tsupport ψ ⊆ Ioo (1 : ℝ) 2) (σ : ℝ) :
    (∀ n : ℕ, ContDiff ℝ n (oscillationLogAmplitude ψ σ)) ∧
      tsupport (oscillationLogAmplitude ψ σ) ⊆ Ioo 0 (log 2) := by
  refine ⟨fun n => ((hψ n).comp Real.contDiff_exp).mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)), ?_⟩
  have hc : IsClosed (exp ⁻¹' tsupport ψ) := (isClosed_tsupport ψ).preimage continuous_exp
  have hs : Function.support (oscillationLogAmplitude ψ σ) ⊆ exp ⁻¹' tsupport ψ := by
    intro u hu
    apply subset_tsupport ψ
    intro h0
    apply hu
    simp [oscillationLogAmplitude, h0]
  intro u hu
  have h := hsupp (closure_minimal hs hc hu)
  exact ⟨one_lt_exp_iff.mp h.1, (lt_log_iff_exp_lt (by norm_num)).mpr h.2⟩

theorem logIntegral_tail {ψ : ℝ → ℝ} (hψ : ∀ n : ℕ, ContDiff ℝ n ψ)
    (hsupp : tsupport ψ ⊆ Ioo (1 : ℝ) 2) (σ q : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ T t : ℝ,
      ‖oscillationLogIntegral ψ σ q T t‖ * |t|^n ≤ C * (1+|T|)^n := by
  obtain ⟨hA, hs⟩ := logAmplitude_smooth hψ hsupp σ
  exact phase_fourier_decay hA (log_nonneg (by norm_num)) hs q n

theorem logIntegral_decay {ψ : ℝ → ℝ} (hψ : ∀ n : ℕ, ContDiff ℝ n ψ)
    (hsupp : tsupport ψ ⊆ Ioo (1 : ℝ) 2) (σ q : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T t : ℝ,
      ‖oscillationLogIntegral ψ σ q T t‖ * (1+|t|)^n ≤ K * (1+|T|)^n := by
  obtain ⟨C, hC⟩ := logIntegral_tail hψ hsupp σ q n
  let A := oscillationLogAmplitude ψ σ
  let M₀ := ∫ u in (0:ℝ)..log 2, |A u|
  have hb : (0:ℝ) ≤ log 2 := log_nonneg (by norm_num)
  have hM₀ : 0 ≤ M₀ := intervalIntegral.integral_nonneg hb (fun _ _ => abs_nonneg _)
  have htriv (T t : ℝ) : ‖oscillationLogIntegral ψ σ q T t‖ ≤ M₀ := by
    unfold oscillationLogIntegral
    refine (intervalIntegral.norm_integral_le_integral_norm hb).trans_eq ?_
    apply intervalIntegral.integral_congr
    intro u _
    simp only [norm_mul, phaseUnit_norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rfl
  refine ⟨2^n * (M₀ + |C|), by positivity, fun T t => ?_⟩
  have hT1 : 1 ≤ (1+|T|)^n := one_le_pow₀ (by linarith [abs_nonneg T])
  have h2 : (1+|t|)^n ≤ 2^n * (1 + |t|^n) := by
    rcases le_or_gt |t| 1 with h | h
    · calc (1+|t|)^n ≤ 2^n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ ≤ 2^n * (1 + |t|^n) := le_mul_of_one_le_right (by positivity)
            (by linarith [pow_nonneg (abs_nonneg t) n])
    · calc (1+|t|)^n ≤ (2*|t|)^n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = 2^n * |t|^n := mul_pow _ _ _
        _ ≤ 2^n * (1 + |t|^n) := by gcongr; linarith
  have hI := norm_nonneg (oscillationLogIntegral ψ σ q T t)
  calc ‖oscillationLogIntegral ψ σ q T t‖ * (1+|t|)^n
      ≤ ‖oscillationLogIntegral ψ σ q T t‖ * (2^n * (1 + |t|^n)) :=
        mul_le_mul_of_nonneg_left h2 hI
    _ = 2^n * (‖oscillationLogIntegral ψ σ q T t‖ +
        ‖oscillationLogIntegral ψ σ q T t‖ * |t|^n) := by ring
    _ ≤ 2^n * (M₀ * (1+|T|)^n + |C| * (1+|T|)^n) :=
        mul_le_mul_of_nonneg_left (add_le_add
          ((htriv T t).trans (le_mul_of_one_le_right hM₀ hT1))
          ((hC T t).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))))
          (by positivity)
    _ = 2^n * (M₀ + |C|) * (1+|T|)^n := by ring

theorem signedWindow_continuous {d β Z : ℝ} (hd : 0 < d) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (signedWindow d β ψ Z) := by
  unfold signedWindow
  have h : Continuous (fun x : ℝ => x ^ (2/d)) := Real.continuous_rpow_const (by positivity)
  fun_prop

theorem signedWindow_support {d β Z : ℝ} (hZ : 0 < Z) {ψ : ℝ → ℝ}
    (hsupp : Function.support ψ ⊆ Ioo (1 : ℝ) 2) :
    Function.support (signedWindow d β ψ Z) ⊆ Icc Z (2*Z) := by
  intro x hx
  have hψx : ψ (x / Z) ≠ 0 := by
    intro h0
    apply hx
    simp [signedWindow, h0]
  obtain ⟨h₁, h₂⟩ := hsupp hψx
  rw [lt_div_iff₀ hZ, one_mul] at h₁
  rw [div_lt_iff₀ hZ] at h₂
  exact ⟨h₁.le, h₂.le⟩

theorem signed_pairing_integrable {g : ℂ → ℂ} (hg : Continuous g) {x : ℝ} {k : ℝ}
    (hk : Upper (fun t => g (line x t)) k) {d β Z : ℝ} (hd : 0 < d) (hZ : 0 < Z)
    {ψ : ℝ → ℝ} (hψ : ∀ n : ℕ, ContDiff ℝ n ψ) (hsupp : tsupport ψ ⊆ Ioo (1 : ℝ) 2) :
    Integrable (fun t => g (line x t) * mellin (signedWindow d β ψ Z) (line x t)) := by
  obtain ⟨Cg, hCg, hgb⟩ := hk
  obtain ⟨n, hn⟩ := exists_nat_ge (k + 2)
  obtain ⟨K, hK, hKb⟩ := logIntegral_decay hψ hsupp x (2/d) n
  let T₀ := -(π * d * Z ^ (2/d))
  have hsupp' : Function.support ψ ⊆ Ioo (1 : ℝ) 2 := (subset_tsupport ψ).trans hsupp
  have hf := signedWindow_continuous (β := β) (Z := Z) hd (hψ 0).continuous
  have hfs := signedWindow_support (d := d) (β := β) hZ hsupp'
  have hcont : Continuous (fun t => g (line x t) * mellin (signedWindow d β ψ Z) (line x t)) :=
    (hg.comp (by unfold line; fun_prop)).mul
      ((mellin_compact_differentiable hf hZ hfs).continuous.comp (by unfold line; fun_prop))
  refine (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)).const_mul
    (Cg * Z^x * (K * (1+|T₀|)^n)) |>.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have h1 : 0 < 1 + |t| := by positivity
  rw [norm_mul, norm_signedWindow_mellin hZ hsupp', Real.norm_eq_abs]
  have hI := hKb T₀ t
  have hgt := hgb t
  have hpow : (1+|t|)^k * (1+|t|)^(-(2:ℝ)) * (1+|t|)^n ≤ (1+|t|)^n * (1+|t|)^(-(2:ℝ)) *
      (1+|t|)^(k+2) := by
    rw [← rpow_natCast]
    have : (1+|t|)^k * (1+|t|)^(-(2:ℝ)) * (1+|t|)^((n:ℕ):ℝ) =
        (1+|t|)^((n:ℕ):ℝ) * (1+|t|)^(-(2:ℝ)) * (1+|t|)^k := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
      (by linarith)) (by positivity)
  have hkey : (1+|t|)^k ≤ (1+|t|)^(-(2:ℝ)) * (1+|t|)^n := by
    rw [← rpow_natCast, ← rpow_add h1]
    exact rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
  have hZx : 0 ≤ Z^x := by positivity
  have hIn := norm_nonneg (oscillationLogIntegral ψ x (2/d) T₀ t)
  calc ‖g (line x t)‖ * (Z^x * ‖oscillationLogIntegral ψ x (2/d) T₀ t‖)
      ≤ Cg * (1+|t|)^k * (Z^x * ‖oscillationLogIntegral ψ x (2/d) T₀ t‖) :=
        mul_le_mul_of_nonneg_right hgt (by positivity)
    _ ≤ Cg * ((1+|t|)^(-(2:ℝ)) * (1+|t|)^n) * (Z^x * ‖oscillationLogIntegral ψ x (2/d) T₀ t‖) := by
        gcongr
    _ = Cg * Z^x * (1+|t|)^(-(2:ℝ)) * (‖oscillationLogIntegral ψ x (2/d) T₀ t‖ * (1+|t|)^n) := by
        ring
    _ ≤ Cg * Z^x * (1+|t|)^(-(2:ℝ)) * (K * (1+|T₀|)^n) := by gcongr
    _ = Cg * Z^x * (K * (1+|T₀|)^n) * (1 + ‖t‖)^(-(2:ℝ)) := by rw [Real.norm_eq_abs]; ring

theorem signed_pairing_eq {a : Coeff} {g : ℂ → ℂ} (hg : Differentiable ℂ g) (ho : FiniteOrder g)
    (hs : ∀ z : ℂ, 1 < z.re → LSeriesHasSum a z (g z)) {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {k₂ kσ : ℝ} (hk₂ : Upper (fun t => g (line 2 t)) k₂) (hkσ : Upper (fun t => g (line σ t)) kσ)
    {d β Z : ℝ} (hd : 0 < d) (hZ : 0 < Z)
    {ψ : ℝ → ℝ} (hψ : ∀ n : ℕ, ContDiff ℝ n ψ) (hsupp : tsupport ψ ⊆ Ioo (1 : ℝ) 2) :
    (∑' n : ℕ, a n * signedWindow d β ψ Z n) = ((1 / (2*π) : ℝ) : ℂ) *
      ∫ t : ℝ, g (line σ t) * mellin (signedWindow d β ψ Z) (line σ t) := by
  let f := signedWindow d β ψ Z
  have hsupp' : Function.support ψ ⊆ Ioo (1 : ℝ) 2 := (subset_tsupport ψ).trans hsupp
  have hf : Continuous f := signedWindow_continuous hd (hψ 0).continuous
  have hfs : Function.support f ⊆ Icc Z (2*Z) := signedWindow_support hZ hsupp'
  have hright (t : ℝ) : LSeriesHasSum a (line 2 t) (g (line 2 t)) := hs _ (by simp)
  have hi : Complex.VerticalIntegrable (mellin f) 2 := by
    have h1 : Upper (fun t : ℝ => (fun _ : ℂ => (1 : ℂ)) (line 2 t)) 0 :=
      ⟨1, one_pos, fun t => by simp⟩
    have h := signed_pairing_integrable (x := 2) continuous_const h1 hd hZ (β := β) hψ hsupp
    change Integrable (fun t => mellin f (line 2 t))
    simpa only [one_mul, f] using h
  rw [coefficient_mellin_inversion (f := f) (F := g) (σ := 2) (fun _ _ => hf.continuousAt)
    (mellin_compact_convergent hf hZ hfs 2) hi hright]
  let H (z : ℂ) := g z * mellin f z
  let H₁ (z : ℂ) := H (scale 1 z)
  have hH : Differentiable ℂ H := hg.mul (mellin_compact_differentiable hf hZ hfs)
  have hHo : FiniteOrder H := ho.mul (mellin_compact_finiteOrder hf hZ hfs)
  have he (x t : ℝ) : H₁ (line x t) = H (line (1+x) t) := by
    unfold H₁
    rw [scale_line, one_mul, one_mul]
  have hiR : Integrable (fun t => H₁ (line 1 t)) := by
    simpa only [he, show (1:ℝ)+1=2 by norm_num, H, f] using
      signed_pairing_integrable hg.continuous hk₂ hd hZ (β := β) hψ hsupp
  have hiL : Integrable (fun t => H₁ (line (σ-1) t)) := by
    simpa only [he, show 1+(σ-1) = σ by ring, H, f] using
      signed_pairing_integrable hg.continuous hkσ hd hZ (β := β) hψ hsupp
  have hh := entire_integrable_strip_shift (hH.comp (scale_diff 1)) (hHo.rescale 1)
    (by norm_num : |(1 : ℝ)| ≤ 1) (by rw [abs_le]; constructor <;> linarith) hiR hiL
  change ((1/(2*π) : ℝ) : ℂ) * (∫ t : ℝ, H (line 2 t)) =
    ((1/(2*π) : ℝ) : ℂ) * ∫ t : ℝ, H (line σ t)
  change (∫ t : ℝ, H₁ (line 1 t)) = (∫ t : ℝ, H₁ (line (σ-1) t)) at hh
  simpa only [he, show (1:ℝ)+1=2 by norm_num, show 1+(σ-1) = σ by ring] using
    congrArg (fun z : ℂ => ((1/(2*π) : ℝ) : ℂ)*z) hh

theorem exp_window_le {d u : ℝ} (hd : 5 ≤ d) (hu : u ∈ Icc 0 (log 2)) :
    1 ≤ exp ((2/d)*u) ∧ exp ((2/d)*u) ≤ 7/5 := by
  have hq : 0 ≤ 2/d := by positivity
  refine ⟨one_le_exp (mul_nonneg hq hu.1), ?_⟩
  have h1 : (2/d)*u ≤ (2/5)*log 2 := by
    have : 2/d ≤ 2/5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
    nlinarith [hu.1, hu.2, log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  have h2 : (2/5)*log 2 ≤ log (7/5) := by
    have h3 := one_sub_inv_le_log_of_pos (show (0:ℝ) < 7/5 by norm_num)
    have h4 := log_two_lt_d9
    norm_num at h3 h4 ⊢
    linarith
  calc exp ((2/d)*u) ≤ exp (log (7/5)) := exp_le_exp.mpr (h1.trans h2)
    _ = 7/5 := exp_log (by norm_num)

theorem meanbig_pointwise {I : ℝ → ℝ → ℂ} {d C₁ C₂ Cn Cg : ℝ} {k m : ℕ} (hd : 5 ≤ d)
    (hC₂ : 0 ≤ C₂) (hCg : 0 ≤ Cg)
    (h₁ : ∀ T t : ℝ, T ≠ 0 → ‖I T t‖ ≤ C₁ / √|T|)
    (h₂ : ∀ T t D : ℝ, 0 < D → |T| ≤ (21*d/2)*D →
      (∀ u ∈ Icc 0 (log 2), D ≤ |t + T*(2/d)*exp ((2/d)*u)|) → ‖I T t‖ ≤ C₂ / D^2)
    (hn : ∀ T t : ℝ, ‖I T t‖ * |t|^(m+k+2) ≤ Cn * (1+|T|)^(m+k+2))
    {G : ℝ → ℝ} (hG : ∀ t, 0 ≤ G t ∧ G t ≤ Cg * (1+|t|)^k)
    {T U : ℝ} (hT : 1 ≤ T) (hU : 1 ≤ U) (t : ℝ) :
    G t * ‖I (-(5*d*T/8)) t‖ ≤
      C₁ / √(5*d*T/8) * (Ioc (11*T/10) (19*T/10)).indicator G t +
      C₂ * (84/(5*T))^2 * (Ioc (-U) U).indicator G t +
      Cg * 2^k * (2 * |Cn| * (1+5*d*T/8)^(m+k+2) / U^m) * (1+t^2)⁻¹ := by
  have hT₀ : 0 < T := by linarith
  have hd₀ : 0 < d := by linarith
  have hTd : 0 < 5*d*T/8 := by positivity
  have habs : |(-(5*d*T/8))| = 5*d*T/8 := by rw [abs_neg, abs_of_pos hTd]
  have hGt := hG t
  have hi₁ : 0 ≤ (Ioc (11*T/10) (19*T/10)).indicator G t := indicator_nonneg (fun s _ => (hG s).1) t
  have hi₂ : 0 ≤ (Ioc (-U) U).indicator G t := indicator_nonneg (fun s _ => (hG s).1) t
  have ht₃ : 0 ≤ Cg * 2^k * (2 * |Cn| * (1+5*d*T/8)^(m+k+2) / U^m) * (1+t^2)⁻¹ := by
    have : 0 < U^m := by positivity
    positivity
  by_cases hJ : t ∈ Ioc (11*T/10) (19*T/10)
  · rw [indicator_of_mem hJ]
    have hb := h₁ (-(5*d*T/8)) t (by linarith)
    rw [habs] at hb
    have : 0 ≤ C₂ * (84/(5*T))^2 * (Ioc (-U) U).indicator G t := by positivity
    calc G t * ‖I (-(5*d*T/8)) t‖ ≤ G t * (C₁ / √(5*d*T/8)) := mul_le_mul_of_nonneg_left hb hGt.1
      _ = C₁ / √(5*d*T/8) * G t := mul_comm _ _
      _ ≤ _ := by linarith
  by_cases hV : t ∈ Ioc (-U) U
  · rw [indicator_of_mem hV, indicator_of_notMem hJ]
    let D := (5*T/4 + |t|)/21
    have hD : 0 < D := by positivity
    have hDT : 5*T/84 ≤ D := by dsimp [D]; linarith [abs_nonneg t]
    have hL : |(-(5*d*T/8))| ≤ (21*d/2)*D := by
      rw [habs]; dsimp [D]; nlinarith [abs_nonneg t]
    have hder : ∀ u ∈ Icc 0 (log 2), D ≤ |t + (-(5*d*T/8))*(2/d)*exp ((2/d)*u)| := by
      intro u hu
      obtain ⟨e1, e2⟩ := exp_window_le hd hu
      have he : (-(5*d*T/8))*(2/d)*exp ((2/d)*u) = -(5*T/4)*exp ((2/d)*u) := by
        field_simp
        ring
      rw [he]
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hJ
      dsimp [D]
      have hlo : 5*T/4 ≤ 5*T/4*exp ((2/d)*u) := le_mul_of_one_le_right (by positivity) e1
      have hhi : 5*T/4*exp ((2/d)*u) ≤ 5*T/4*(7/5) := mul_le_mul_of_nonneg_left e2 (by positivity)
      rcases hJ with hJ | hJ
      · rw [show t + -(5*T/4)*exp ((2/d)*u) = -(5*T/4*exp ((2/d)*u) - t) by ring, abs_neg,
          abs_of_pos (show 0 < 5*T/4*exp ((2/d)*u) - t by linarith)]
        rcases abs_cases t with ⟨ht, h0⟩ | ⟨ht, h0⟩ <;> rw [ht] <;> linarith
      · have ht : 0 < t := by linarith
        rw [show t + -(5*T/4)*exp ((2/d)*u) = t - 5*T/4*exp ((2/d)*u) by ring,
          abs_of_pos (show 0 < t - 5*T/4*exp ((2/d)*u) by linarith), abs_of_pos ht]
        linarith
    have hb := h₂ _ t D hD hL hder
    have hb' : ‖I (-(5*d*T/8)) t‖ ≤ C₂ * (84/(5*T))^2 := by
      refine hb.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h5 : (5*T/84)^2 ≤ D^2 := pow_le_pow_left₀ (by positivity) hDT 2
      have : C₂ * (84/(5*T))^2 * (5*T/84)^2 = C₂ := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ C₂ * (84/(5*T))^2)]
    calc G t * ‖I (-(5*d*T/8)) t‖ ≤ G t * (C₂ * (84/(5*T))^2) :=
          mul_le_mul_of_nonneg_left hb' hGt.1
      _ = C₂ * (84/(5*T))^2 * G t := mul_comm _ _
      _ ≤ _ := by
        have : 0 ≤ C₁ / √(5*d*T/8) * 0 := by simp
        linarith
  · rw [indicator_of_notMem hV, indicator_of_notMem hJ, mul_zero, mul_zero, zero_add, zero_add]
    have htU : U ≤ |t| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hV
      rcases hV with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have ht1 : 1 ≤ |t| := hU.trans htU
    have hP := hn (-(5*d*T/8)) t
    rw [habs] at hP
    set P := Cn * (1+5*d*T/8)^(m+k+2)
    have hPa : P ≤ |Cn| * (1+5*d*T/8)^(m+k+2) :=
      mul_le_mul_of_nonneg_right (le_abs_self Cn) (by positivity)
    have hIn := norm_nonneg (I (-(5*d*T/8)) t)
    have hsplit : ‖I (-(5*d*T/8)) t‖ * |t|^(m+k+2) =
        (|t|^k * ‖I (-(5*d*T/8)) t‖) * (|t|^m * t^2) := by
      rw [show m+k+2 = m+k+2 from rfl, pow_add, pow_add, ← sq_abs t]
      ring
    have hUm : U^m ≤ |t|^m := pow_le_pow_left₀ (by linarith) htU m
    have ht2 : (1+t^2)/2 ≤ t^2 := by
      have : 1 ≤ t^2 := by rw [← sq_abs]; nlinarith
      linarith
    have hkey : (|t|^k * ‖I (-(5*d*T/8)) t‖) * (U^m * ((1+t^2)/2)) ≤
        |Cn| * (1+5*d*T/8)^(m+k+2) := by
      calc (|t|^k * ‖I (-(5*d*T/8)) t‖) * (U^m * ((1+t^2)/2))
          ≤ (|t|^k * ‖I (-(5*d*T/8)) t‖) * (|t|^m * t^2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hUm ht2 (by positivity) (by positivity))
              (by positivity)
        _ = ‖I (-(5*d*T/8)) t‖ * |t|^(m+k+2) := hsplit.symm
        _ ≤ P := hP
        _ ≤ _ := hPa
    have hUm0 : 0 < U^m := by positivity
    have hI' : |t|^k * ‖I (-(5*d*T/8)) t‖ ≤
        2 * |Cn| * (1+5*d*T/8)^(m+k+2) / U^m * (1+t^2)⁻¹ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hUm0, mul_assoc, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      nlinarith [hkey]
    have hg : G t ≤ Cg * 2^k * |t|^k := by
      refine hGt.2.trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hCg
    calc G t * ‖I (-(5*d*T/8)) t‖ ≤ Cg * 2^k * |t|^k * ‖I (-(5*d*T/8)) t‖ :=
          mul_le_mul_of_nonneg_right hg hIn
      _ = Cg * 2^k * (|t|^k * ‖I (-(5*d*T/8)) t‖) := by ring
      _ ≤ Cg * 2^k * (2 * |Cn| * (1+5*d*T/8)^(m+k+2) / U^m * (1+t^2)⁻¹) :=
          mul_le_mul_of_nonneg_left hI' (by positivity)
      _ = _ := by ring

theorem tau_bounds {d : ℕ} (hd : 5 ≤ d) : 0 < tau d ∧ (d:ℝ) * tau d ≤ 1/400 := by
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0:ℝ) < (d:ℝ) - 1 := by linarith
  unfold tau
  refine ⟨by positivity, ?_⟩
  rw [show (d:ℝ) * (1 / (100 * (d:ℝ) * ((d:ℝ) - 1))) = 1 / (100 * ((d:ℝ) - 1)) by
    field_simp]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem meanbig_exponent {d : ℕ} (hd : 5 ≤ d) {σ : ℝ} (hσ₀ : 1/2 ≤ σ) :
    -2 + (1 + 1/(d:ℝ)) * (5/4 + (d:ℝ)*(1-σ)/2) ≤ (d:ℝ)/2 * (1 - tau d - σ) - 1/5 := by
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hτ := (tau_bounds hd).2
  have h1 : (1 + 1/(d:ℝ)) * (5/4 + (d:ℝ)*(1-σ)/2) =
      5/4 + (d:ℝ)*(1-σ)/2 + 5/4*(1/(d:ℝ)) + (1-σ)/2 := by
    field_simp
    ring
  have h2 : 1/(d:ℝ) ≤ 1/5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdR
  rw [h1]
  nlinarith

theorem moment_l1 {f : ℝ → ℂ} (hf : Continuous f) {U Dm x : ℝ} (hU : 0 < U)
    (hb : normalizedSecondMoment f U ≤ Dm * U^x) :
    ∫ t in (-U)..U, ‖f t‖ ≤ √2 * Dm * U^(1 + x) := by
  have hcs := integral_norm_mul_le_secondMoment (f := f) (g := fun _ => (1:ℂ)) hf
    continuous_const hU
  have h1 : normalizedSecondMoment (fun _ => (1:ℂ)) U = √2 := by
    unfold normalizedSecondMoment
    congr 1
    simp only [norm_one, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp
    ring
  simp only [mul_one] at hcs
  rw [h1] at hcs
  refine hcs.trans ?_
  rw [rpow_add hU, rpow_one]
  have := mul_le_mul_of_nonneg_left hb hU.le
  nlinarith [Real.sqrt_nonneg 2]

theorem offline_exponent_le {d σ : ℝ} (hσ : σ < 1) (hd : 0 ≤ d) :
    max 0 (d*(1+1-2*σ)/4-1/2) + 1/4 ≤ 1/4 + d*(1-σ)/2 := by
  have h1 : 0 ≤ d*(1-σ)/2 := div_nonneg (mul_nonneg hd (by linarith)) (by norm_num)
  have h2 : d*(1+1-2*σ)/4-1/2 ≤ d*(1-σ)/2 := by nlinarith
  have := max_le h1 h2
  linarith

theorem meanbig_a2 {C₂ Dm T U d σ γ Y : ℝ} (hT1 : 1 ≤ T) (hC₂ : 0 ≤ C₂)
    (hDm : 0 ≤ Dm) (hU : U = T^(1+1/d)) (hY : Y ≤ √2 * Dm * U^(5/4 + d*(1-σ)/2))
    (hexp : -2 + (1+1/d)*(5/4 + d*(1-σ)/2) ≤ γ - 1/5) :
    C₂ * (84/(5*T))^2 * Y ≤ C₂ * (84/5)^2 * √2 * Dm * T^(γ - 1/5) := by
  have hT₀ : 0 < T := by linarith
  have hUp : U^(5/4 + d*(1-σ)/2) = T^((1+1/d)*(5/4 + d*(1-σ)/2)) := by
    rw [hU, ← rpow_mul hT₀.le]
  have ha₂ : C₂ * (84/(5*T))^2 = C₂ * (84/5)^2 * T^(-2:ℝ) := by
    rw [rpow_neg hT₀.le, rpow_two, div_pow, mul_pow, div_pow]
    field_simp
  have hK : 0 ≤ C₂ * (84/5)^2 * √2 * Dm := by positivity
  calc C₂ * (84/(5*T))^2 * Y ≤ C₂ * (84/(5*T))^2 * (√2 * Dm * U^(5/4 + d*(1-σ)/2)) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
    _ = C₂ * (84/5)^2 * √2 * Dm * (T^(-2:ℝ) * T^((1+1/d)*(5/4 + d*(1-σ)/2))) := by
        rw [ha₂, hUp]; ring
    _ = C₂ * (84/5)^2 * √2 * Dm * T^(-2 + (1+1/d)*(5/4 + d*(1-σ)/2)) := by rw [← rpow_add hT₀]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hT1 hexp) hK

theorem meanbig_a3 {Cg Cn T d γ : ℝ} {k m : ℕ} (hT : 2 ≤ T) (hd : 5 ≤ d)
    (hm : (m:ℝ) = d*(k+3)) (hγ : -1 ≤ γ - 1/5) (hCg : 0 ≤ Cg) :
    Cg * 2^k * (2 * |Cn| * (1+5*d*T/8)^(m+k+2) / (T^(1+1/d))^m) ≤
      Cg * 2^k * (2 * |Cn| * d^(m+k+2)) * T^(γ - 1/5) := by
  have hT₀ : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hd₀ : 0 < d := by linarith
  have hUm : (T^(1+1/d))^m = T^(m+k+2+1) := by
    rw [← rpow_natCast, ← rpow_mul hT₀.le, ← rpow_natCast]
    congr 1
    push_cast
    rw [hm]
    field_simp
    ring
  have hb : (1+5*d*T/8)^(m+k+2) ≤ d^(m+k+2) * T^(m+k+2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hTinv : T^(m+k+2) / T^(m+k+2+1) = T^(-1:ℝ) := by
    rw [pow_succ T (m+k+2), rpow_neg_one]
    field_simp
  have hT1' : T^(-1:ℝ) ≤ T^(γ - 1/5) := rpow_le_rpow_of_exponent_le hT1 hγ
  have hK : 0 ≤ Cg * 2^k * (2 * |Cn| * d^(m+k+2)) := by positivity
  rw [hUm]
  calc Cg * 2^k * (2 * |Cn| * (1+5*d*T/8)^(m+k+2) / T^(m+k+2+1))
      ≤ Cg * 2^k * (2 * |Cn| * (d^(m+k+2) * T^(m+k+2)) / T^(m+k+2+1)) := by
        gcongr
    _ = Cg * 2^k * (2 * |Cn| * d^(m+k+2)) * (T^(m+k+2) / T^(m+k+2+1)) := by ring
    _ = Cg * 2^k * (2 * |Cn| * d^(m+k+2)) * T^(-1:ℝ) := by rw [hTinv]
    _ ≤ _ := mul_le_mul_of_nonneg_left hT1' hK

theorem meanbig_final {c c₅ C₁ K₂ K₃ T γ X Y d a₂ a₃ Zs : ℝ} (hT1 : 1 ≤ T) (hd : 0 < d)
    (hC₁ : 0 < C₁) (hc : 0 < c) (hc₅ : 0 < c₅) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hY : a₂ * Y ≤ K₂ * T^(γ - 1/5)) (ha₃ : a₃ ≤ K₃ * T^(γ - 1/5))
    (hs : T^(-(1/5:ℝ)) ≤ π * c * c₅ / (K₂ + K₃ * π + 1)) (hZs : 0 < Zs)
    (hmain : c * (Zs * (c₅ * T^γ)) ≤
      1/(2*π) * (Zs * (C₁ / √(5*d*T/8) * X + a₂ * Y + a₃ * π))) :
    π * c * c₅ * √(5*d/8) / C₁ * T^(1/2 + γ) ≤ X := by
  have hT₀ : 0 < T := by linarith
  have hTg : 0 < T^γ := by positivity
  set a₁ := C₁ / √(5*d*T/8)
  have hstep : 2*π*c*c₅*T^γ ≤ a₁ * X + a₂ * Y + a₃ * π := by
    have h2π : 0 < 2*π := by positivity
    rw [show 1/(2*π) * (Zs * (a₁ * X + a₂ * Y + a₃ * π)) =
      Zs * ((a₁ * X + a₂ * Y + a₃ * π) / (2*π)) by ring,
      show c * (Zs * (c₅ * T^γ)) = Zs * (c * c₅ * T^γ) by ring] at hmain
    have h' := le_of_mul_le_mul_left hmain hZs
    rw [le_div_iff₀ h2π] at h'
    linarith
  have hsplit : T^(γ - 1/5) = T^γ * T^(-(1/5:ℝ)) := by
    rw [← rpow_add hT₀]; ring_nf
  have hpc : 0 < π * c * c₅ := by positivity
  have hrest : a₂ * Y + a₃ * π ≤ π*c*c₅*T^γ := by
    have h1 : a₂ * Y + a₃ * π ≤ (K₂ + K₃ * π) * T^(γ - 1/5) := by
      have := mul_le_mul_of_nonneg_right ha₃ pi_pos.le
      nlinarith
    have h2 : (K₂ + K₃ * π) * (π * c * c₅ / (K₂ + K₃ * π + 1)) ≤ π * c * c₅ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    rw [hsplit] at h1
    have h3 : (K₂ + K₃ * π) * (T^γ * T^(-(1/5:ℝ))) ≤
        (K₂ + K₃ * π) * (T^γ * (π * c * c₅ / (K₂ + K₃ * π + 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hTg.le) (by positivity)
    have h4 : (K₂ + K₃ * π) * (T^γ * (π * c * c₅ / (K₂ + K₃ * π + 1))) ≤ π * c * c₅ * T^γ := by
      have := mul_le_mul_of_nonneg_right h2 hTg.le
      linarith
    linarith
  have hX1 : π*c*c₅*T^γ ≤ a₁ * X := by linarith
  have hsq : √(5*d*T/8) = √(5*d/8) * T^(1/2:ℝ) := by
    rw [show 5*d*T/8 = 5*d/8 * T by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow T]
  have hsq0 : 0 < √(5*d*T/8) := Real.sqrt_pos.mpr (by positivity)
  have hX2 : π*c*c₅*T^γ * √(5*d*T/8) ≤ C₁ * X := by
    have := mul_le_mul_of_nonneg_right hX1 hsq0.le
    calc π*c*c₅*T^γ * √(5*d*T/8) ≤ a₁ * X * √(5*d*T/8) := this
      _ = C₁ * X := by
          change C₁ / √(5*d*T/8) * X * √(5*d*T/8) = C₁ * X
          field_simp
  rw [rpow_add hT₀, div_mul_eq_mul_div, div_le_iff₀ hC₁]
  rw [hsq] at hX2
  calc π * c * c₅ * √(5*d/8) * (T^(1/2:ℝ) * T^γ) = π*c*c₅*T^γ * (√(5*d/8) * T^(1/2:ℝ)) := by
        ring
    _ ≤ C₁ * X := hX2
    _ = X * C₁ := mul_comm _ _

theorem Continuation.meanbig {a : Coeff} {A : Archimedean} {g : ℂ → ℂ}
    (h : Continuation a A 0 g) (ha : a 1 = 1) (hR : Ramanujan a) {d : ℕ} (hd : 5 ≤ d)
    (hA : A.degree = d) (hS : SignedMean a d (tau d)) {σ : ℝ} (hσ₀ : 1/2 ≤ σ)
    (hσ₁ : σ < 1 - 1/d - tau d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      c * T ^ (1/2 + (d:ℝ)/2 * (1 - tau d - σ)) ≤
        ∫ t in (11*T/10)..(19*T/10), ‖g (line σ t)‖ := by
  set dR : ℝ := (d:ℝ) with hdR_def
  have hdR : (5:ℝ) ≤ dR := by rw [hdR_def]; exact_mod_cast hd
  have hd₀ : 0 < dR := by linarith
  obtain ⟨hτ₀, hτ₁⟩ := tau_bounds hd
  set τ := tau d with hτ_def
  have hσ1 : σ < 1 := by
    have : 0 < 1/dR := by positivity
    linarith
  have hσpos : 0 < σ := by linarith
  set γ := dR/2 * (1 - τ - σ) with hγ_def
  have hγ : 1/2 < γ := by
    have h1 : 1/dR < 1 - τ - σ := by linarith
    have h2 : dR/2 * (1/dR) = 1/2 := by field_simp
    rw [hγ_def]
    nlinarith
  have hv (s : ℂ) : value 0 g s = g s := by simp [value]
  have hs : ∀ z : ℂ, 1 < z.re → LSeriesHasSum a z (g z) := fun z hz => by
    simpa using h.series z hz
  obtain ⟨k, hk⟩ := h.vertical_polynomial ha (σ := σ) hσ1.ne
  obtain ⟨k₂, hk₂⟩ := h.vertical_polynomial ha (σ := 2) (by norm_num)
  simp only [hv] at hk hk₂
  obtain ⟨ψ, β, c, hψ, hsupp, hc, hev⟩ := hS
  have hsupp' : Function.support ψ ⊆ Ioo (1 : ℝ) 2 := (subset_tsupport ψ).trans hsupp
  have hq : 0 < 2/dR := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := logIntegral_central (hψ 2) hsupp σ hq
  obtain ⟨C₂, hC₂, h₂⟩ := logIntegral_nonstationary (hψ 2) hsupp σ hq (L := 21*dR/2)
    (by positivity)
  set m := d*(k+3) with hm_def
  obtain ⟨Cn, hCn⟩ := logIntegral_tail hψ hsupp σ (2/dR) (m+k+2)
  obtain ⟨Dm, hDm, hDmb⟩ := h.offline_moment_bound ha hR hR.coeffMass one_pos le_rfl hσ₀ hσ1
    (ε := 1/4) (by norm_num)
  obtain ⟨Cg, hCg, hgb⟩ := hk
  set G : ℝ → ℝ := fun t => ‖g (line σ t)‖ with hG_def
  have hGc : Continuous G := (h.entire.continuous.comp (by unfold line; fun_prop)).norm
  have hG (t : ℝ) : 0 ≤ G t ∧ G t ≤ Cg * (1+|t|)^k := by
    refine ⟨norm_nonneg _, ?_⟩
    have := hgb t
    rwa [rpow_natCast] at this
  set c₅ := (5/(8*π))^γ with hc₅_def
  have hc₅ : 0 < c₅ := by positivity
  set K₂ := C₂ * (84/5)^2 * √2 * Dm with hK₂_def
  set K₃ := Cg * 2^k * (2 * |Cn| * dR^(m+k+2)) with hK₃_def
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  set ε₀ := π * c * c₅ / (K₂ + K₃ * π + 1) with hε₀_def
  have hε₀ : 0 < ε₀ := by positivity
  have hlin : Tendsto (fun T : ℝ => 5*T/(8*π)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 5)).atTop_div_const (by positivity)
  have hZt := (tendsto_rpow_atTop (by positivity : 0 < dR/2)).comp hlin
  have hevT := hZt.eventually hev
  have hsmall := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).eventually
    (eventually_le_nhds hε₀)
  refine ⟨π * c * c₅ * √(5*dR/8) / C₁, by positivity, ?_⟩
  filter_upwards [hevT, hsmall, eventually_ge_atTop (2:ℝ)] with T hT hTs hT2
  have hT₀ : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  set Z := (5*T/(8*π))^(dR/2) with hZ_def
  change c * Z ^ (1 - τ) ≤ (∑' n : ℕ, a n * signedWindow dR β ψ Z n).re at hT
  have hZ : 0 < Z := by positivity
  have hZq : Z^(2/dR) = 5*T/(8*π) := by
    rw [hZ_def, ← rpow_mul (by positivity), show dR/2*(2/dR) = 1 by field_simp, rpow_one]
  have hT' : -(π * dR * Z^(2/dR)) = -(5*dR*T/8) := by
    rw [hZq]; field_simp
  set U := T^(1 + 1/dR) with hU_def
  have hU1 : 1 ≤ U := one_le_rpow hT1 (by positivity)
  set I := oscillationLogIntegral ψ σ (2/dR) with hI_def
  set a₁ := C₁ / √(5*dR*T/8)
  set a₂ := C₂ * (84/(5*T))^2
  set a₃ := Cg * 2^k * (2 * |Cn| * (1+5*dR*T/8)^(m+k+2) / U^m)
  set J := Ioc (11*T/10) (19*T/10)
  set V := Ioc (-U) U
  have hpt := fun t => meanbig_pointwise (I := I) (k := k) (m := m) hdR hC₂ hCg.le h₁ h₂
    hCn hG hT1 hU1 t
  let f := signedWindow dR β ψ Z
  have hpair := signed_pairing_eq h.entire h.order hs hσpos hσ1 hk₂ ⟨Cg, hCg, hgb⟩ hd₀ hZ
    (β := β) hψ hsupp
  have hint := (signed_pairing_integrable (x := σ) h.entire.continuous ⟨Cg, hCg, hgb⟩ hd₀ hZ
    (β := β) hψ hsupp).norm
  have hnormF (t : ℝ) : ‖g (line σ t) * mellin f (line σ t)‖ = Z^σ * (G t * ‖I (-(5*dR*T/8)) t‖) := by
    rw [norm_mul, norm_signedWindow_mellin hZ hsupp', hT']
    simp only [hG_def, hI_def]
    ring
  have hJi : Integrable (J.indicator G) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hGc.integrableOn_Ioc
  have hVi : Integrable (V.indicator G) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hGc.integrableOn_Ioc
  have hBi : Integrable (fun t => Z^σ * (a₁ * J.indicator G t + a₂ * V.indicator G t +
      a₃ * (1+t^2)⁻¹)) :=
    (((hJi.const_mul a₁).add (hVi.const_mul a₂)).add (integrable_inv_one_add_sq.const_mul a₃)).const_mul _
  have hmono : (∫ t, ‖g (line σ t) * mellin f (line σ t)‖) ≤
      ∫ t, Z^σ * (a₁ * J.indicator G t + a₂ * V.indicator G t + a₃ * (1+t^2)⁻¹) := by
    refine integral_mono hint hBi (fun t => ?_)
    dsimp only
    rw [hnormF]
    exact mul_le_mul_of_nonneg_left (hpt t) (by positivity)
  have hX : ∫ t, J.indicator G t = ∫ t in (11*T/10)..(19*T/10), G t := by
    rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith)]
  have hY : ∫ t, V.indicator G t = ∫ t in (-U)..U, G t := by
    rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith)]
  have hBint : (∫ t, Z^σ * (a₁ * J.indicator G t + a₂ * V.indicator G t + a₃ * (1+t^2)⁻¹)) =
      Z^σ * (a₁ * (∫ t in (11*T/10)..(19*T/10), G t) + a₂ * (∫ t in (-U)..U, G t) + a₃ * π) := by
    rw [integral_const_mul, integral_add (f := fun t => a₁ * J.indicator G t + a₂ * V.indicator G t)
      (g := fun t => a₃ * (1+t^2)⁻¹) ((hJi.const_mul a₁).add (hVi.const_mul a₂))
      (integrable_inv_one_add_sq.const_mul a₃),
      integral_add (f := fun t => a₁ * J.indicator G t) (g := fun t => a₂ * V.indicator G t)
      (hJi.const_mul a₁) (hVi.const_mul a₂),
      integral_const_mul, integral_const_mul, integral_const_mul, hX, hY,
      integral_univ_inv_one_add_sq]
  set X := ∫ t in (11*T/10)..(19*T/10), G t
  set Y := ∫ t in (-U)..U, G t
  have hmain : c * Z^(1-τ) ≤ (1/(2*π)) * (Z^σ * (a₁ * X + a₂ * Y + a₃ * π)) := by
    refine hT.trans ((Complex.re_le_norm _).trans ?_)
    rw [hpair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
    exact hmono.trans_eq hBint
  have hTU : T ≤ U := by
    calc T = T^(1:ℝ) := (rpow_one T).symm
      _ ≤ U := rpow_le_rpow_of_exponent_le hT1 (le_add_of_nonneg_right (by positivity))
  have hU0 : 0 < U := by linarith
  have hD := hDmb U (hT2.trans hTU)
  rw [hA] at hD
  have hYb : Y ≤ √2 * Dm * U^(5/4 + dR*(1-σ)/2) := by
    have hl := moment_l1 (f := fun t => value 0 g (line σ t))
      (by simp only [hv]; exact h.entire.continuous.comp (continuous_line σ)) hU0
      (hD.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hU1
        (offline_exponent_le hσ1 hd₀.le)) hDm))
    have hYe : Y = ∫ t in (-U)..U, ‖value 0 g (line σ t)‖ := by
      simp only [hv]
      rfl
    rw [hYe]
    refine hl.trans_eq ?_
    rw [show (1:ℝ) + (1/4 + dR*(1-σ)/2) = 5/4 + dR*(1-σ)/2 by ring]
  have hexp := meanbig_exponent hd hσ₀
  rw [← hdR_def, ← hτ_def, ← hγ_def] at hexp
  have hY₂ := meanbig_a2 hT1 hC₂ hDm hU_def hYb hexp
  have ha₃ := meanbig_a3 (Cg := Cg) (Cn := Cn) (k := k) (m := m) (γ := γ) hT2 hdR
    (by rw [hm_def, hdR_def]; push_cast; ring) (by linarith) hCg.le
  have hZpow : Z^(1-τ) = Z^σ * (c₅ * T^γ) := by
    have h1 : Z^(1-τ-σ) = c₅ * T^γ := by
      rw [hZ_def, ← rpow_mul (by positivity), ← hγ_def, show 5*T/(8*π) = 5/(8*π) * T by ring,
        mul_rpow (by positivity) hT₀.le]
    rw [show 1 - τ = σ + (1 - τ - σ) by ring, rpow_add hZ, h1]
  have hZs : 0 < Z^σ := by positivity
  rw [hZpow] at hmain
  exact meanbig_final hT1 hd₀ hC₁ hc hc₅ hK₂ hK₃ hY₂ ha₃ hTs hZs hmain

end Selberg
