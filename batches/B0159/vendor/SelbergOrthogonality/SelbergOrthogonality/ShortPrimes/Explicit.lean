module

public import SelbergOrthogonality.ShortPrimes.HorizontalEdges
public import SelbergOrthogonality.ShortPrimes.WeightedResidues
public import SelbergOrthogonality.ShortPrimes.ZetaHeight
public import SelbergOrthogonality.ShortPrimes.MeanSquareOfDecomp

@[expose] public section

noncomputable section

open Complex Set Metric

namespace Selberg.ShortPrimes

private theorem zetaLogDeriv_differentiableAt (hRH : _root_.RiemannHypothesis) {s : ℂ}
    (hspos : 0 < s.re) (hsne : s.re ≠ 1 / 2) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (deriv riemannZeta / riemannZeta) s := by
  have hz : riemannZeta s ≠ 0 := fun h => hsne (re_eq_half_of_riemannZeta_eq_zero hRH hspos hs1 h)
  exact (analyticAt_riemannZeta hs1).deriv.differentiableAt.div
    (differentiableAt_riemannZeta hs1) hz

private theorem holomorphicOn_logDeriv_riemannZeta (hRH : _root_.RiemannHypothesis) (T : ℝ) :
    HolomorphicOn (deriv riemannZeta / riemannZeta) ((Icc (3 / 4 : ℝ) 2) ×ℂ (Icc (-T) T) \ {1}) := by
  intro s hs
  have hre := (Complex.mem_reProdIm.mp hs.1).1.1
  exact (zetaLogDeriv_differentiableAt hRH (by linarith) (by linarith) hs.2).differentiableWithinAt

private theorem logDeriv_quarter_bound (hRH : _root_.RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re = 1 / 4 →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * Real.log (|s.im| + 3) := by
  obtain ⟨D, hD, hdisc⟩ := zeta_disc_bound hRH
  let S : ℝ → ℂ := fun t => ((1 / 4 : ℝ) : ℂ) + t * I
  let f : ℝ → ℝ := fun t => ‖deriv riemannZeta (S t) / riemannZeta (S t)‖
  have hS : Continuous S := continuous_const.add (continuous_ofReal.mul continuous_const)
  have hre (t : ℝ) : (S t).re = 1 / 4 := by simp [S]
  have him (t : ℝ) : (S t).im = t := by simp [S]
  have hd (t : ℝ) : DifferentiableAt ℂ (deriv riemannZeta / riemannZeta) (S t) := by
    apply zetaLogDeriv_differentiableAt hRH
    · rw [hre]; norm_num
    · rw [hre]; norm_num
    · intro h
      have ht := hre t
      rw [h, Complex.one_re] at ht
      norm_num at ht
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.2
    intro t
    exact ((hd t).continuousAt.comp hS.continuousAt).norm
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-3 : ℝ) 3).Nonempty from ⟨0, by norm_num⟩) hf.continuousOn
  let C := f t₀ + 4 * D + 1
  have hf0 (t : ℝ) : 0 ≤ f t := norm_nonneg _
  have hC : 0 < C := by dsimp [C]; linarith [hf0 t₀]
  refine ⟨C, hC, fun s hs => ?_⟩
  have hlog : 1 ≤ Real.log (|s.im| + 3) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [abs_nonneg s.im, Real.exp_one_lt_d9]
  by_cases ht : 3 ≤ |s.im|
  · have hsep (ρ : ℂ) (hρ : ρ.re = 1 / 2) (_ : riemannZeta ρ = 0) :
        (1 / 4 : ℝ) ≤ ‖s - ρ‖ := by
      have h := Complex.abs_re_le_norm (s - ρ)
      rw [Complex.sub_re, hs, hρ] at h
      norm_num at h ⊢
      exact h
    have h := hdisc s (1 / 4) (by rw [hs]) (by rw [hs]; norm_num)
      ht (by norm_num) (by norm_num) hsep
    have hlog' := Real.log_le_log (by linarith : 0 < |s.im|) (by linarith : |s.im| ≤ |s.im| + 3)
    have hDle : 4 * D ≤ C := by dsimp [C]; linarith [hf0 t₀]
    calc
      _ ≤ D * Real.log |s.im| / (1 / 4) := h
      _ = (4 * D) * Real.log |s.im| := by ring
      _ ≤ (4 * D) * Real.log (|s.im| + 3) := mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hDle (by linarith)
  · have he : S s.im = s := by
      apply Complex.ext
      · rw [hre, hs]
      · rw [him]
    have hs' : s.im ∈ Icc (-3 : ℝ) 3 := abs_le.mp (le_of_lt (lt_of_not_ge ht))
    have hbound : f s.im ≤ f t₀ := isMaxOn_iff.mp ht₀ _ hs'
    change ‖deriv riemannZeta (S s.im) / riemannZeta (S s.im)‖ ≤ f t₀ at hbound
    rw [he] at hbound
    have hle : f t₀ ≤ C := by dsimp [C]; linarith
    refine hbound.trans (hle.trans ?_)
    calc
      C = C * 1 := by ring
      _ ≤ C * Real.log (|s.im| + 3) := mul_le_mul_of_nonneg_left hlog hC.le

private theorem exists_outer_edges_of_RH (hRH : _root_.RiemannHypothesis) {F : ℝ → ℝ}
    (diffF : ContDiff ℝ 1 F) (hFsupp : F.support ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 < x → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ T : ℝ, 3 ≤ T →
      ‖I₂ F ε T x (3 / 4)‖ ≤ C * x / (ε * T) ∧
      ‖I₈ F ε T x (3 / 4)‖ ≤ C * x / (ε * T) := by
  obtain ⟨D, hD, hdisc⟩ := zeta_disc_bound hRH
  obtain ⟨C, hC, houter⟩ := smoothed_outer_edges diffF hFsupp
  refine ⟨C * (4 * D), by positivity, fun x hx ε hε hε1 T hT => ?_⟩
  refine houter x hx ε hε hε1 T hT (4 * D) (by positivity) fun s hsl hsh hsim => ?_
  have hsep (ρ : ℂ) (hρ : ρ.re = 1 / 2) (_ : riemannZeta ρ = 0) :
      (1 / 4 : ℝ) ≤ ‖s - ρ‖ := by
    have h := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re, hρ, abs_of_nonneg (by linarith : 0 ≤ s.re - 1 / 2)] at h
    linarith
  have h := hdisc s (1 / 4) (by linarith) hsh (by rwa [hsim])
    (by norm_num) (by norm_num) hsep
  have hL : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc
    _ ≤ D * Real.log |s.im| / (1 / 4) := h
    _ = (4 * D) * Real.log T := by rw [hsim]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)

theorem continuous_quarter (hRH : _root_.RiemannHypothesis) {F : ℝ → ℝ} (diffF : ContDiff ℝ 1 F)
    (suppF : F.support ⊆ Icc (1 / 2) 2) (Fnonneg : ∀ x > 0, 0 ≤ F x)
    (mass_one : ∫ x in Ioi 0, F x / x = 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Continuous fun t : ℝ =>
      (-deriv riemannZeta (((1 / 4 : ℝ) : ℂ) + t * I)) / riemannZeta (((1 / 4 : ℝ) : ℂ) + t * I) *
        mellin (fun x => (Smooth1 F ε x : ℂ)) (((1 / 4 : ℝ) : ℂ) + t * I) := by
  have hs : Continuous fun t : ℝ => ((1 / 4 : ℝ) : ℂ) + t * I :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hζd : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun s hs =>
    (differentiableAt_riemannZeta hs).differentiableWithinAt
  have hζ' : DifferentiableOn ℂ (deriv riemannZeta) {1}ᶜ := hζd.deriv isOpen_compl_singleton
  have hf : ∀ s : ℂ, s.re = 1 / 4 → ContinuousAt (fun s : ℂ =>
      (-deriv riemannZeta s) / riemannZeta s * mellin (fun x => (Smooth1 F ε x : ℂ)) s) s := by
    intro s hsre
    have hs1 : s ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      rw [hsre] at this
      norm_num at this
    have hs0 : riemannZeta s ≠ 0 := by
      intro h0
      have := re_eq_half_of_riemannZeta_eq_zero hRH (by rw [hsre]; norm_num) hs1 h0
      rw [hsre] at this
      norm_num at this
    have c1 : ContinuousAt (deriv riemannZeta) s :=
      (hζ'.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)).continuousAt
    have c2 : ContinuousAt riemannZeta s := (differentiableAt_riemannZeta hs1).continuousAt
    have c3 : ContinuousAt (mellin fun x => (Smooth1 F ε x : ℂ)) s :=
      (Smooth1MellinDifferentiable diffF suppF ⟨hε, hε1⟩ Fnonneg mass_one
        (by rw [hsre]; norm_num)).continuousAt
    exact (c1.neg.div c2 hs0).mul c3
  refine continuous_iff_continuousAt.2 fun t => ?_
  exact (hf (((1 / 4 : ℝ) : ℂ) + t * I) (by simp)).comp
    (f := fun t : ℝ => ((1 / 4 : ℝ) : ℂ) + t * I) hs.continuousAt

theorem norm_R_le (a b c d e f g h k : ℂ) (hk : ‖k‖ ≤ 1) :
    ‖-a + b - c + d + e + f + k * (-g + h)‖ ≤
      ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + (‖g‖ + ‖h‖) := by
  have h1 := norm_add_le (-a + b - c + d + e + f) (k * (-g + h))
  have h2 := norm_add_le (-a + b - c + d + e) f
  have h3 := norm_add_le (-a + b - c + d) e
  have h4 := norm_add_le (-a + b - c) d
  have h5 := norm_sub_le (-a + b) c
  have h6 := norm_add_le (-a) b
  have h7 : ‖k * (-g + h)‖ ≤ ‖g‖ + ‖h‖ := by
    rw [norm_mul]
    have := norm_add_le (-g) h
    rw [norm_neg] at this
    calc ‖k‖ * ‖-g + h‖ ≤ 1 * ‖-g + h‖ := by gcongr
      _ ≤ _ := by linarith
  rw [norm_neg] at h6
  linarith

theorem log_mul_le_kappa {d X : ℝ} (hd : 0 < d) (hX : 2 ≤ X) :
    Real.log (d * X) ≤ (|Real.log d| / Real.log 2 + 1) * Real.log X := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  rw [Real.log_mul hd.ne' (by linarith)]
  have : Real.log d ≤ |Real.log d| / Real.log 2 * Real.log X := by
    calc Real.log d ≤ |Real.log d| := le_abs_self _
      _ = |Real.log d| / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ |Real.log d| / Real.log 2 * Real.log X := by gcongr
  linarith

theorem log_sq_add_le {X u : ℝ} (hX : 3 ≤ X) (hu0 : 0 ≤ u) (hu : u ≤ 5) :
    Real.log (X ^ 2 + u) ≤ 3 * Real.log X := by
  have : X ^ 2 + u ≤ X ^ 3 := by nlinarith
  calc Real.log (X ^ 2 + u) ≤ Real.log (X ^ 3) := Real.log_le_log (by positivity) this
    _ = 3 * Real.log X := by rw [Real.log_pow]; norm_num

private def smoothingMellin (F : ℝ → ℝ) (ε : ℝ) : ℂ → ℂ :=
  mellin (fun x ↦ (Smooth1 F ε x : ℂ))

private def quarterWeight (F : ℝ → ℝ) (ε : ℝ) (t : ℝ) : ℂ :=
  let s : ℂ := ((1 / 4 : ℝ) : ℂ) + t * I
  (1 / (2 * Real.pi * I)) * I * (-deriv riemannZeta s / riemannZeta s * smoothingMellin F ε s)

private def explicitRemainder (F : ℝ → ℝ) (ε T : ℝ) (W : Multiset ℂ) (x : ℝ) : ℂ :=
  (errPsi x : ℂ) - (W.map fun ρ => -smoothingMellin F ε ρ * (x : ℂ) ^ ρ).sum -
    ∫ t in -T..T, quarterWeight F ε t * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I)

private def residueIdentity (F : ℝ → ℝ) (ε T : ℝ) (W : Multiset ℂ) (x : ℝ) : Prop :=
  HIntegral (SmoothedChebyshevIntegrand F ε x) (1 / 4) (3 / 4) (-T) -
      HIntegral (SmoothedChebyshevIntegrand F ε x) (1 / 4) (3 / 4) T +
      VIntegral (SmoothedChebyshevIntegrand F ε x) (3 / 4) (-T) T -
      VIntegral (SmoothedChebyshevIntegrand F ε x) (1 / 4) (-T) T =
    -(2 * Real.pi * I * (W.map fun ρ => smoothingMellin F ε ρ * (x : ℂ) ^ ρ).sum)

private theorem explicitRemainder_eq (hRH : _root_.RiemannHypothesis) {F : ℝ → ℝ}
    (diffF : ContDiff ℝ 1 F) (suppF : F.support ⊆ Icc (1 / 2) 2)
    (Fnonneg : ∀ x > 0, 0 ≤ F x) (mass_one : ∫ x in Ioi 0, F x / x = 1)
    {ε T x : ℝ} {W : Multiset ℂ} (hε0 : 0 < ε) (hε1 : ε < 1) (hT0 : 0 < T)
    (hx3 : 3 < x) (hres : residueIdentity F ε T W x) :
    explicitRemainder F ε T W x = -(SmoothedChebyshev F ε x - (Chebyshev.psi x : ℂ)) +
      I₁ F ε x T - I₂ F ε T x (3 / 4) + I₈ F ε T x (3 / 4) + I₉ F ε x T +
      (smoothingMellin F ε 1 - 1) * x + (1 / (2 * Real.pi * I)) *
        (-HIntegral (SmoothedChebyshevIntegrand F ε x) (1 / 4) (3 / 4) (-T) +
          HIntegral (SmoothedChebyshevIntegrand F ε x) (1 / 4) (3 / 4) T) := by
  let k : ℂ := 1 / (2 * Real.pi * I)
  have hk2 : k * (2 * Real.pi * I) = 1 := by
    dsimp [k]
    field_simp
  have hpull := SmoothedChebyshevPull1 hε0 hε1 x hx3 hT0 (σ₁ := 3 / 4) (by norm_num) (by norm_num)
    (holomorphicOn_logDeriv_riemannZeta hRH T) suppF Fnonneg mass_one diffF
  have hI37 : I₃₇ F ε T x (3 / 4) =
      k * VIntegral (SmoothedChebyshevIntegrand F ε x) (3 / 4) (-T) T := rfl
  have hV14 : (∫ t in -T..T, quarterWeight F ε t * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I)) =
      k * VIntegral (SmoothedChebyshevIntegrand F ε x) (1 / 4) (-T) T := by
    rw [VIntegral, smul_eq_mul, ← mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    simp only [quarterWeight, k, smoothingMellin, SmoothedChebyshevIntegrand]
    ring
  have hsum : (W.map fun ρ => -smoothingMellin F ε ρ * (x : ℂ) ^ ρ).sum =
      -(W.map fun ρ => smoothingMellin F ε ρ * (x : ℂ) ^ ρ).sum := by
    rw [← Multiset.sum_map_neg]
    congr 1
    refine Multiset.map_congr rfl fun ρ _ => ?_
    ring
  unfold explicitRemainder
  unfold residueIdentity at hres
  rw [hsum, hV14]
  rw [hI37] at hpull
  simp only [smoothingMellin] at hres ⊢
  push_cast [errPsi]
  linear_combination hpull + k * hres -
    (W.map fun ρ => mellin (fun y ↦ (Smooth1 F ε y : ℂ)) ρ * (x : ℂ) ^ ρ).sum * hk2

private theorem exists_explicitRemainder_bound (hRH : _root_.RiemannHypothesis) {F : ℝ → ℝ}
    (diffF : ContDiff ℝ 1 F) (hFsupp : F.support ⊆ Icc (1 / 2) 2)
    (Fnonneg : ∀ x > 0, 0 ≤ F x) (mass_one : ∫ x in Ioi 0, F x / x = 1)
    {c d cg : ℝ} (hc : 0 < c) (hcd : c < d) (cgpos : 0 < cg) :
    ∃ ε₀ Cr : ℝ, 0 < ε₀ ∧ 0 ≤ Cr ∧
      ∀ {X ε T : ℝ} {W : Multiset ℂ}, 4 ≤ X → 3 < c * X → 0 < ε → ε < 1 → ε < ε₀ →
        ε * X = 3 / c → X ^ 2 ≤ T →
        (∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 3 / 4 → |s.im| = T →
          ‖deriv riemannZeta s / riemannZeta s‖ ≤ cg * Real.log (X ^ 2 + 4) ^ 2) →
        ∀ x ∈ Icc (c * X) (d * X), residueIdentity F ε T W x →
          ‖explicitRemainder F ε T W x‖ ≤ Cr * Real.log X := by
  obtain ⟨c₀, c₀pos, h₀⟩ := SmoothedChebyshevClose diffF hFsupp Fnonneg mass_one
  obtain ⟨ε₀, cm, ε₀pos, cmpos, hm⟩ := MellinOfSmooth1cExplicit diffF hFsupp mass_one
  obtain ⟨c₁, c₁pos, h₁⟩ := I1Bound hFsupp diffF Fnonneg mass_one
  obtain ⟨c₉, c₉pos, h₉⟩ := I9Bound hFsupp diffF Fnonneg mass_one
  obtain ⟨c₂, c₂pos, h₂₈⟩ := exists_outer_edges_of_RH hRH diffF hFsupp
  obtain ⟨ch, chpos, hH⟩ := smoothed_inner_edges diffF hFsupp Fnonneg mass_one
  have hd : 0 < d := hc.trans hcd
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := 3 / c with hK
  have hK0 : 0 < K := by positivity
  set κ := |Real.log d| / Real.log 2 + 1
  have hκ0 : 0 < κ := by positivity
  set Cr := c₀ * K * d * κ + c₁ * d * κ / K + c₂ * d / K + c₂ * d / K + c₉ * d * κ / K +
    cm * K * d + (ch * (9 * cg) * d + ch * (9 * cg) * d) with hCr
  refine ⟨ε₀, Cr, ε₀pos, by positivity, fun {X ε T W} hX4 hcX hε0 hε1 hεε₀ hεX hT1 hTgood x hx hres => ?_⟩
  have hX0 : 0 < X := by linarith only [hX4]
  have hT3 : 3 < T := by nlinarith only [hX4, hT1, sq_nonneg (X - 4)]
  have hT0 : 0 < T := by linarith only [hT3]
  have hlX1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have h := Real.exp_one_lt_d9
    linarith only [h, hX4]
  have hlXX : Real.log X ≤ X :=
    (Real.log_le_sub_one_of_pos hX0).trans (sub_le_self _ zero_le_one)
  have hx3 : 3 < x := hcX.trans_le hx.1
  have hx0 : 0 < x := by linarith only [hx3]
  have hx1 : 1 ≤ x := by linarith only [hx3]
  have hxd : x ≤ d * X := hx.2
  let k : ℂ := 1 / (2 * Real.pi * I)
  have hknorm : ‖k‖ ≤ 1 := contour_factor_norm
  let M := smoothingMellin F ε
  let SC := SmoothedChebyshev F ε x
  rw [explicitRemainder_eq hRH diffF hFsupp Fnonneg mass_one hε0 hε1 hT0 hx3 hres]
  refine (norm_R_le _ _ _ _ _ _ _ _ k hknorm).trans ?_
  have hlx : Real.log x ≤ κ * Real.log X :=
    (Real.log_le_log hx0 hxd).trans (log_mul_le_kappa hd (by linarith))
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlX0 : 0 ≤ Real.log X := zero_le_one.trans hlX1
  have hκlog : 0 ≤ κ * Real.log X := mul_nonneg hκ0.le hlX0
  have hdK : 0 ≤ d * K := mul_nonneg hd.le hK0.le
  have hεx : ε * x ≤ d * K := by
    calc ε * x ≤ ε * (d * X) := mul_le_mul_of_nonneg_left hxd hε0.le
      _ = d * (ε * X) := by ring
      _ = d * K := by rw [hεX]
  have hxεT : x / (ε * T) ≤ d / K := by
    rw [div_le_div_iff₀ (by positivity) hK0]
    have hmul := mul_le_mul_of_nonneg_right hT1 (mul_nonneg hd.le hε0.le)
    calc x * K ≤ d * X * K := mul_le_mul_of_nonneg_right hxd hK0.le
      _ = X ^ 2 * (d * ε) := by rw [← hεX]; ring
      _ ≤ T * (d * ε) := hmul
      _ = d * (ε * T) := by ring
  have hxεT0 : 0 ≤ x / (ε * T) := by positivity
  have ba : ‖SC - (Chebyshev.psi x : ℂ)‖ ≤ c₀ * K * d * κ * Real.log X := by
    have h2 : 2 < x * ε := by
      have hmul : c * X * ε ≤ x * ε := mul_le_mul_of_nonneg_right hx.1 hε0.le
      have e : c * X * ε = 3 := by rw [mul_assoc, mul_comm X, hεX, hK]; field_simp
      linarith only [hmul, e]
    refine (h₀ x hx3 ε hε0 hε1 h2).trans ?_
    calc c₀ * ε * x * Real.log x = c₀ * (ε * x) * Real.log x := by ring
      _ ≤ c₀ * (d * K) * (κ * Real.log X) := by
        have hmul := mul_le_mul hεx hlx hlx0 hdK
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul c₀pos.le
      _ = c₀ * K * d * κ * Real.log X := by ring
  have bb : ‖I₁ F ε x T‖ ≤ c₁ * d * κ / K * Real.log X := by
    refine (h₁ ε hε0 hε1 x hx3 hT3).trans ?_
    calc c₁ * x * Real.log x / (ε * T) = c₁ * Real.log x * (x / (ε * T)) := by ring
      _ ≤ c₁ * (κ * Real.log X) * (d / K) := by
        have hmul := mul_le_mul hlx hxεT hxεT0 hκlog
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul c₁pos.le
      _ = c₁ * d * κ / K * Real.log X := by ring
  have be : ‖I₉ F ε x T‖ ≤ c₉ * d * κ / K * Real.log X := by
    refine (h₉ hε0 hε1 x hx3 hT3).trans ?_
    calc c₉ * x * Real.log x / (ε * T) = c₉ * Real.log x * (x / (ε * T)) := by ring
      _ ≤ c₉ * (κ * Real.log X) * (d / K) := by
        have hmul := mul_le_mul hlx hxεT hxεT0 hκlog
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul c₉pos.le
      _ = c₉ * d * κ / K * Real.log X := by ring
  have bc : ‖I₂ F ε T x (3 / 4)‖ ≤ c₂ * d / K * Real.log X := by
    refine (h₂₈ x hx3 ε hε0 hε1 T hT3.le).1.trans ?_
    calc c₂ * x / (ε * T) = c₂ * (x / (ε * T)) := by ring
      _ ≤ c₂ * (d / K) := mul_le_mul_of_nonneg_left hxεT c₂pos.le
      _ = c₂ * d / K * 1 := by ring
      _ ≤ c₂ * d / K * Real.log X :=
        mul_le_mul_of_nonneg_left hlX1 (div_nonneg (mul_nonneg c₂pos.le hd.le) hK0.le)
  have bd : ‖I₈ F ε T x (3 / 4)‖ ≤ c₂ * d / K * Real.log X := by
    refine (h₂₈ x hx3 ε hε0 hε1 T hT3.le).2.trans ?_
    calc c₂ * x / (ε * T) = c₂ * (x / (ε * T)) := by ring
      _ ≤ c₂ * (d / K) := mul_le_mul_of_nonneg_left hxεT c₂pos.le
      _ = c₂ * d / K * 1 := by ring
      _ ≤ c₂ * d / K * Real.log X :=
        mul_le_mul_of_nonneg_left hlX1 (div_nonneg (mul_nonneg c₂pos.le hd.le) hK0.le)
  have bf : ‖(M 1 - 1) * (x : ℂ)‖ ≤ cm * K * d * Real.log X := by
    rw [norm_mul, Complex.norm_of_nonneg hx0.le]
    have hm' : ‖M 1 - 1‖ ≤ cm * ε := hm ε ⟨hε0, hεε₀⟩
    calc ‖M 1 - 1‖ * x ≤ cm * ε * x := mul_le_mul_of_nonneg_right hm' hx0.le
      _ = cm * (ε * x) := by ring
      _ ≤ cm * (d * K) := mul_le_mul_of_nonneg_left hεx cmpos.le
      _ = cm * K * d * 1 := by ring
      _ ≤ cm * K * d * Real.log X :=
        mul_le_mul_of_nonneg_left hlX1 (mul_nonneg (mul_nonneg cmpos.le hK0.le) hd.le)
  have hlog4 : Real.log (X ^ 2 + 4) ≤ 3 * Real.log X :=
    log_sq_add_le (X := X) (u := 4) (by linarith only [hX4]) (by norm_num) (by norm_num)
  have hlog40 : 0 ≤ Real.log (X ^ 2 + 4) := Real.log_nonneg (by nlinarith only [sq_nonneg X])
  have hD0 : 0 ≤ cg * Real.log (X ^ 2 + 4) ^ 2 := by positivity
  have hDle : cg * Real.log (X ^ 2 + 4) ^ 2 ≤ 9 * cg * Real.log X ^ 2 := by
    calc cg * Real.log (X ^ 2 + 4) ^ 2 ≤ cg * (3 * Real.log X) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog40 hlog4 2) cgpos.le
      _ = 9 * cg * Real.log X ^ 2 := by ring
  have hx34 : x ^ (3 / 4 : ℝ) ≤ d * X := by
    calc x ^ (3 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
      _ ≤ d * X := hxd
  have bH : ∀ y : ℝ, |y| = T →
      ‖HIntegral (SmoothedChebyshevIntegrand F ε x) (1 / 4) (3 / 4) y‖ ≤
        ch * (9 * cg) * d * Real.log X := by
    intro y hy
    refine (hH x hx1 ε hε0 hε1 T hT0 y _ hy hD0 fun s h1 h2 h3 =>
      hTgood s h1 h2 (h3.trans hy)).trans ?_
    rw [div_le_iff₀ hT0]
    have hx340 : 0 ≤ x ^ (3 / 4 : ℝ) := by positivity
    calc ch * (cg * Real.log (X ^ 2 + 4) ^ 2) * x ^ (3 / 4 : ℝ)
        ≤ ch * (9 * cg * Real.log X ^ 2) * (d * X) := by
          have hDpos : 0 ≤ 9 * cg * Real.log X ^ 2 := by positivity
          have hmul := mul_le_mul hDle hx34 hx340 hDpos
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul chpos.le
      _ = ch * (9 * cg) * d * Real.log X * (Real.log X * X) := by ring
      _ ≤ ch * (9 * cg) * d * Real.log X * (X * X) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlXX hX0.le) (by positivity)
      _ ≤ ch * (9 * cg) * d * Real.log X * T :=
          mul_le_mul_of_nonneg_left (by simpa only [pow_two] using hT1) (by positivity)
  have bg := bH (-T) (by rw [abs_neg, abs_of_pos hT0])
  have bh := bH T (abs_of_pos hT0)
  have hfin : Cr * Real.log X = c₀ * K * d * κ * Real.log X + c₁ * d * κ / K * Real.log X +
      c₂ * d / K * Real.log X + c₂ * d / K * Real.log X + c₉ * d * κ / K * Real.log X +
      cm * K * d * Real.log X + (ch * (9 * cg) * d * Real.log X +
        ch * (9 * cg) * d * Real.log X) := by
    rw [hCr]
    ring
  rw [hfin]
  linarith only [ba, bb, bc, bd, be, bf, bg, bh]

theorem decompData (hRH : _root_.RiemannHypothesis) {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    DecompData c d := by
  obtain ⟨F, hFsmooth, hFnonneg, hFsupp, hFmass⟩ := SmoothExistence
  have diffF : ContDiff ℝ 1 F := hFsmooth.of_le (by simp)
  have Fnonneg : ∀ x > 0, 0 ≤ F x := fun x _ ↦ hFnonneg x
  have mass_one : ∫ x in Ioi 0, F x / x = 1 := by
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  obtain ⟨cg, cgpos, hgood⟩ := exists_good_height hRH
  obtain ⟨ε₀, Cr, ε₀pos, hCr0, hRbound⟩ :=
    exists_explicitRemainder_bound hRH diffF hFsupp Fnonneg mass_one hc hcd cgpos
  obtain ⟨c₃, c₃pos, hq⟩ := logDeriv_quarter_bound hRH
  obtain ⟨c₄, c₄pos, hM⟩ := smoothed_mellin_bound diffF hFsupp Fnonneg mass_one
  obtain ⟨A, hA, hwin⟩ := exists_window_card_le
  set K := 3 / c with hK
  have hK0 : 0 < K := by positivity
  set C := 3 * A + c₄ + 3 * c₃ * c₄ + Cr with hC
  have hAC : 3 * A ≤ C := by nlinarith
  have hc₄C : c₄ ≤ C := by nlinarith
  have hgC : 3 * c₃ * c₄ ≤ C := by nlinarith
  have hCrC : Cr ≤ C := by nlinarith
  refine ⟨3 / c + K + K / ε₀ + 4, C, by positivity, fun X hX => ?_⟩
  have hKε : 0 ≤ K / ε₀ := by positivity
  have hX4 : 4 ≤ X := by have : 0 ≤ 3 / c := by positivity
                         linarith
  have hX0 : 0 < X := by linarith
  have hXK : K < X := by linarith
  have hcX : 3 < c * X := by
    have : 3 / c < X := by linarith
    rwa [div_lt_iff₀ hc, mul_comm] at this
  have hlX1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  have hlX0 : 0 ≤ Real.log X := by linarith
  set ε := K / X with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by rw [hε, div_lt_one hX0]; exact hXK
  have hεε₀ : ε < ε₀ := by
    rw [hε, div_lt_iff₀ hX0]
    have : K / ε₀ < X := by linarith
    rw [div_lt_iff₀ ε₀pos] at this
    linarith
  have hεX : ε * X = K := by rw [hε]; field_simp
  obtain ⟨T, ⟨hT1, hT2⟩, hTgood⟩ := hgood (X ^ 2) (by nlinarith)
  have hT0 : 0 < T := by nlinarith
  have hT3 : 3 < T := by nlinarith
  obtain ⟨W, hWprop, hWord, hres⟩ := exists_W_uniform hRH diffF hFsupp Fnonneg mass_one hT0
    (fun s hs hsT => (hTgood s (by rw [hs]; norm_num) (by rw [hs]; norm_num) hsT).1)
  have hlogT : Real.log (T + 4) ≤ 3 * Real.log X := by
    have h := log_sq_add_le (X := X) (u := T + 4 - X ^ 2) (by linarith) (by linarith) (by linarith)
    rwa [show X ^ 2 + (T + 4 - X ^ 2) = T + 4 from by ring] at h
  set k : ℂ := 1 / (2 * Real.pi * I) with hk
  have hknorm : ‖k‖ ≤ 1 := contour_factor_norm
  set M := mellin (fun x ↦ (Smooth1 F ε x : ℂ)) with hMdef
  set g : ℝ → ℂ := fun t => k * I * ((-deriv riemannZeta (((1 / 4 : ℝ) : ℂ) + t * I)) /
    riemannZeta (((1 / 4 : ℝ) : ℂ) + t * I) * M (((1 / 4 : ℝ) : ℂ) + t * I)) with hg
  set R : ℝ → ℂ := fun x => (errPsi x : ℂ) - (W.map fun ρ => -M ρ * (x : ℂ) ^ ρ).sum -
    ∫ t in -T..T, g t * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I) with hR
  refine ⟨W, fun ρ => -M ρ, g, R, T, hT0.le, hT2, fun ρ hρ => (hWprop ρ hρ).2, ?_, fun ρ hρ => (hWprop ρ hρ).1, ?_, ?_, ?_, ?_,
    fun x _ => by rw [hR]; ring⟩
  · intro τ
    refine (hwin T hT0.le W hWprop hWord τ).trans ?_
    calc A * Real.log (T + 4) ≤ A * (3 * Real.log X) := by gcongr
      _ = 3 * A * Real.log X := by ring
      _ ≤ C * Real.log X := by gcongr
  · intro ρ hρ
    have hre := (hWprop ρ hρ).1
    rw [norm_neg]
    refine (hM ε hε0 hε1 ρ (by rw [hre]; norm_num) (by rw [hre]; norm_num)).trans ?_
    gcongr
  · exact continuous_const.mul
      (continuous_quarter hRH diffF hFsupp Fnonneg mass_one hε0 hε1)
  · intro t ht
    set s := ((1 / 4 : ℝ) : ℂ) + t * I with hs
    have hsre : s.re = 1 / 4 := by simp [hs]
    have hsim : s.im = t := by simp [hs]
    have hsn : 0 < ‖s‖ := norm_pos_iff.2 fun h => by
      have := congrArg Complex.re h
      rw [hsre] at this
      norm_num at this
    have hkI : ‖k * I‖ ≤ 1 := by rw [norm_mul, Complex.norm_I, mul_one]; exact hknorm
    have e1 := hq s hsre
    have e2 := hM ε hε0 hε1 s (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
    have htT : |t| + 3 ≤ T + 4 := by
      have := abs_le.2 ⟨ht.1, ht.2⟩
      linarith
    have e3 : Real.log (|s.im| + 3) ≤ 3 * Real.log X := by
      rw [hsim]
      exact (Real.log_le_log (by positivity) htT).trans hlogT
    have hg1 : ‖g t‖ ≤ ‖deriv riemannZeta s / riemannZeta s‖ * ‖M s‖ := by
      have e : ‖g t‖ = ‖k * I‖ * (‖deriv riemannZeta s / riemannZeta s‖ * ‖M s‖) := by
        simp only [hg, hs, norm_mul, neg_div, norm_neg]
      rw [e]
      calc ‖k * I‖ * (‖deriv riemannZeta s / riemannZeta s‖ * ‖M s‖)
          ≤ 1 * (‖deriv riemannZeta s / riemannZeta s‖ * ‖M s‖) := by gcongr
        _ = _ := one_mul _
    refine hg1.trans ?_
    calc ‖deriv riemannZeta s / riemannZeta s‖ * ‖M s‖
        ≤ (c₃ * (3 * Real.log X)) * (c₄ / ‖s‖) := by
          gcongr
          exact e1.trans (by gcongr)
      _ = 3 * c₃ * c₄ * Real.log X / ‖s‖ := by ring
      _ ≤ C * Real.log X / ‖s‖ := by gcongr
  · intro x hx
    have hx0 : 0 < x := by linarith only [hcX, hx.1]
    change ‖explicitRemainder F ε T W x‖ ≤ C * Real.log X
    have hb := hRbound hX4 hcX hε0 hε1 hεε₀ hεX hT1
      (fun s h₁ h₂ hy => (hTgood s h₁ h₂ hy).2) x hx (hres ε x hε0 hε1 hx0)
    exact hb.trans (mul_le_mul_of_nonneg_right hCrC hlX0)

end Selberg.ShortPrimes
