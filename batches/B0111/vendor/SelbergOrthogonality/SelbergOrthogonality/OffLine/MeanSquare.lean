module

public import SelbergOrthogonality.OffLine.RightMoment
public import SelbergOrthogonality.OscillationConvolutionMoment
public import SelbergOrthogonality.OscillationEstimate

@[expose] public section

noncomputable section

open Finset MeasureTheory Real Set

namespace Selberg

theorem moment_add_le {T : ℝ} (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    normalizedSecondMoment (fun t => f t+g t) T ≤
      normalizedSecondMoment f T+normalizedSecondMoment g T := by
  let F : Fin 2 → ℝ → ℂ := ![f,g]
  have hF (j : Fin 2) : Continuous (F j) := by fin_cases j <;> simpa [F]
  change normalizedSecondMoment (f+g) T ≤ _
  simpa only [Fin.sum_univ_two, F, Matrix.cons_val_zero, Matrix.cons_val_one] using
    normalizedSecondMoment_sum_le univ hT (fun j _ => hF j)

theorem moment_const {T : ℝ} (hT : 0 < T) (c : ℂ) :
    normalizedSecondMoment (fun _ => c) T = √2*‖c‖ := by
  unfold normalizedSecondMoment
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show T⁻¹*((T- -T)*‖c‖^2) = 2*‖c‖^2 by field_simp; ring,
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2), sqrt_sq (norm_nonneg _)]

theorem moment_const_mul {T : ℝ} (c : ℂ) (f : ℝ → ℂ) :
    normalizedSecondMoment (fun t => c*f t) T = ‖c‖*normalizedSecondMoment f T := by
  unfold normalizedSecondMoment
  simp_rw [norm_mul, mul_pow]
  rw [intervalIntegral.integral_const_mul, mul_left_comm, sqrt_mul (sq_nonneg _),
    sqrt_sq (norm_nonneg _)]

theorem moment_norm {f : ℝ → ℂ} {T : ℝ} :
    normalizedSecondMoment (fun t => (‖f t‖:ℂ)) T = normalizedSecondMoment f T := by
  unfold normalizedSecondMoment
  simp_rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

theorem Continuation.smoothed_right_moment {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) (hR : Ramanujan a)
    {σ b γ η r₁ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hb : 0 ≤ b) (hη : 0 < η)
    (hr₁ : 0 < r₁) (hr₁' : r₁ < 1) (hρ : γ/2 - σ ≤ r₁)
    (hr : 0 < γ/2 - σ + 1/2 + η) (hr' : γ/2 - σ + 1/2 + η < 1)
    {Ca : ℝ} (hmass : ∀ j, ∑ n ∈ degreeDyadicInterval j, ‖a n‖^2 ≤ Ca * ((2:ℝ)^j)^γ) :
    ∃ C ≥ (0:ℝ), ∀ T ≥ (2:ℝ),
      let R := fun t => ∫ v : ℝ,
        (g (line σ t+line 1 v)/(line σ t-1)^m) *
          gaussianSmoothingKernel (log (T^b)) (line 1 v) / line 1 v
      Continuous R ∧ normalizedSecondMoment R T ≤
        C * ((T^b)^r₁ + √(T⁻¹)*(T^b)^(γ/2-σ+1/2+η)) := by
  choose C hC hCs using fun j : ℕ =>
    smoothing_series_moment hR hσ₀ hb hη hr₁ hr₁' hρ hr hr' hmass j
  let D (j : ℕ) := (m.choose j : ℝ) * ((1-σ)⁻¹)^j
  have hD (j : ℕ) : 0 ≤ D j := by dsimp [D]; positivity
  refine ⟨∑ j ∈ range (m+1), D j*C j, sum_nonneg (fun j _ => mul_nonneg (hD j) (hC j)), ?_⟩
  intro T hT
  let u := log (T^b)
  let f (j : ℕ) (t : ℝ) := ∑' n : ℕ, LSeries.term a (line σ t) n *
    gaussianSmoothingCoefficient j (u-log (n:ℝ))
  let E (j : ℕ) (t : ℝ) := ((m.choose j : ℕ):ℂ) * ((line σ t-1)⁻¹)^j
  have hne (t : ℝ) : line σ t ≠ 1 := fun he => hσ₁.ne (by simpa using congrArg Complex.re he)
  have hEf (j : ℕ) : Continuous (fun t => E j t*f j t) := by
    have he : Continuous (fun t => (line σ t-1)⁻¹) :=
      (by unfold line; fun_prop : Continuous (fun t => line σ t-1)).inv₀
        (fun t => sub_ne_zero.mpr (hne t))
    exact ((he.pow _).const_mul _).mul (hCs j T hT).1
  have hEn (j : ℕ) (t : ℝ) : ‖E j t‖ ≤ D j := by
    unfold E D
    rw [norm_mul, Complex.norm_natCast, norm_pow, norm_inv]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    apply inv_anti₀ (sub_pos.mpr hσ₁)
    have h := Complex.abs_re_le_norm (line σ t-1)
    simpa only [Complex.sub_re, Complex.one_re, line_re, abs_of_neg (sub_neg.mpr hσ₁),
      neg_sub] using h
  have hf (t : ℝ) : (∫ v : ℝ, (g (line σ t+line 1 v)/(line σ t-1)^m) *
        gaussianSmoothingKernel u (line 1 v) / line 1 v) =
      ∑ j ∈ range (m+1), E j t*f j t := by
    rw [h.gaussian_smoothing_coefficients hσ₀ hσ₁]
    simp_rw [gaussianSmoothedWeight_expansion (hne t), mul_sum]
    rw [Summable.tsum_finsetSum (fun j _ => ?_)]
    · apply sum_congr rfl
      intro j _
      unfold E f
      rw [← tsum_mul_left]
      exact tsum_congr (fun n => by ring)
    · exact (((hCs j T hT).2.1 t).mul_left (E j t)).congr (fun n => by unfold E; ring)
  have hfun : (fun t => ∑ j ∈ range (m+1), E j t*f j t) =
      ∑ j ∈ range (m+1), (fun t => E j t*f j t) := by
    funext t
    exact (Finset.sum_apply t _ (fun j t => E j t*f j t)).symm
  let R (t : ℝ) := ∫ v : ℝ, (g (line σ t+line 1 v)/(line σ t-1)^m) *
        gaussianSmoothingKernel u (line 1 v) / line 1 v
  change Continuous R ∧ normalizedSecondMoment R T ≤ _
  rw [show R = _ from funext hf, hfun]
  refine ⟨?_, ?_⟩
  · rw [← hfun]
    exact continuous_finsetSum _ (fun j _ => hEf j)
  · refine (normalizedSecondMoment_sum_le _ (by linarith) (fun j _ => hEf j)).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [mul_assoc]
    exact ((normalizedSecondMoment_le_mul (by linarith) (hD j) (hEf j) (hCs j T hT).1
      (fun t _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hEn j t) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hCs j T hT).2.2 (hD j)))

theorem Continuation.offline_recurrence {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) (ha : a 1 = 1) (hR : Ramanujan a)
    {σ σ' b γ η r₁ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hσ'₀ : 1/2 ≤ σ') (hσ'₁ : σ' < 1)
    (hsum : 1 < σ + σ') (hb : 0 ≤ b) (hη : 0 < η)
    (hr₁ : 0 < r₁) (hr₁' : r₁ < 1) (hρ : γ/2 - σ ≤ r₁)
    (hr : 0 < γ/2 - σ + 1/2 + η) (hr' : γ/2 - σ + 1/2 + η < 1)
    {Ca : ℝ} (hmass : ∀ j, ∑ n ∈ degreeDyadicInterval j, ‖a n‖^2 ≤ Ca * ((2:ℝ)^j)^γ) :
    ∃ C ≥ (0:ℝ), ∀ T ≥ (2:ℝ),
      normalizedSecondMoment (fun t => value m g (line σ t)) T ≤
        C * ((T^b)^r₁ + √(T⁻¹)*(T^b)^(γ/2-σ+1/2+η)) + C +
          C * T^(b*(1-σ'-σ)+A.degree*(σ'-1/2)) *
            normalizedSecondMoment (fun t => value m g (line σ' t)) (2*T) := by
  let y := 1-σ'-σ
  have hy : y < 0 := by dsimp [y]; linarith
  have hy₁ : -1 ≤ y := by dsimp [y]; linarith
  obtain ⟨Cr,hCr,hright⟩ := h.smoothed_right_moment hR hσ₀ hσ₁ hb hη hr₁ hr₁' hρ hr hr' hmass
  obtain ⟨Cl,hCl,hleft⟩ := h.smoothed_left_bound ha hσ₁ hσ'₀ hσ'₁ hsum hb
  let jump := gaussianSmoothingMass 0 1 - gaussianSmoothingMass 0 y
  have hjump : jump ≠ 0 := gaussianSmoothingMass_difference_ne_zero one_pos hy
  have hJ : 0 < ‖jump‖ := norm_pos_iff.mpr hjump
  let I := ∫ v : ℝ, gaussianMomentKernel m v
  have hI : 0 ≤ I := integral_nonneg (fun _ => by unfold gaussianMomentKernel; positivity)
  let C := (Cr + √2*Cl + Cl*√2*I) / ‖jump‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun T hT => ?_⟩
  have hTp : 0 < T := by linarith
  let B := T^b
  let X := (T^b)^r₁ + √(T⁻¹)*(T^b)^(γ/2-σ+1/2+η)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let f (t : ℝ) := value m g (line σ t)
  let f' (t : ℝ) := value m g (line σ' t)
  let R (t : ℝ) := ∫ v : ℝ, (g (line σ t+line 1 v)/(line σ t-1)^m) *
    gaussianSmoothingKernel (log B) (line 1 v) / line 1 v
  let L (t : ℝ) := ∫ v : ℝ, (g (line σ t+line y v)/(line σ t-1)^m) *
    gaussianSmoothingKernel (log B) (line y v) / line y v
  let K (t : ℝ) := ∫ v in -T..T, gaussianMomentKernel m v * ‖f' (t+v)‖
  let M := Cl*T^(b*y+A.degree*(σ'-1/2))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf : Continuous f := h.continuous_vertical hσ₁.ne
  have hf' : Continuous f' := h.continuous_vertical hσ'₁.ne
  have hK : Continuous K := by
    unfold K
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold gaussianMomentKernel
    fun_prop
  have hK₀ (t : ℝ) : 0 ≤ K t := intervalIntegral.integral_nonneg_of_forall (by linarith)
    (fun v => by unfold gaussianMomentKernel; positivity)
  let P (t : ℝ) := (‖R t‖:ℂ) + (Cl:ℂ) + (M:ℂ)*(K t:ℂ)
  have hRc : Continuous R := (hright T hT).1
  have hPc : Continuous P := by unfold P; fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖f t‖ ≤ ‖jump‖⁻¹*‖P t‖ := by
    have hs := h.smoothed_shift ha hσ₀.ne' hy hy₁
      (by dsimp [y]; linarith : σ + y < 1).ne (t := t) (u := log B)
    change R t = L t + f t*jump at hs
    have heq : f t*jump = R t-L t := by rw [hs]; ring
    have hl := (norm_sub_le (R t) (L t)).trans
      (add_le_add (le_refl _) (hleft T hT t (abs_le.mpr ht)))
    change ‖R t-L t‖ ≤ ‖R t‖+(Cl+M*K t) at hl
    rw [← heq,norm_mul] at hl
    unfold P
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg
        (add_nonneg (add_nonneg (norm_nonneg _) hCl) (mul_nonneg hM (hK₀ t))),
      ← div_eq_inv_mul, le_div_iff₀ hJ]
    linarith
  have hKm : normalizedSecondMoment (fun t => (K t:ℂ)) T ≤
      √2*I*normalizedSecondMoment f' (2*T) := by
    have hkc : Continuous (fun v => (gaussianMomentKernel m v:ℂ)) := by
      unfold gaussianMomentKernel; fun_prop
    have hh := convolution_normalizedSecondMoment hTp hkc (Complex.continuous_ofReal.comp hf'.norm)
    change normalizedSecondMoment (fun t => ∫ v in -T..T, (gaussianMomentKernel m v:ℂ) *
      (‖f' (t+v)‖:ℂ)) T ≤ √2*(∫ v in -T..T, ‖(gaussianMomentKernel m v:ℂ)‖) *
      normalizedSecondMoment (fun t => (‖f' t‖:ℂ)) (2*T) at hh
    have hke : (fun t => ∫ v in -T..T, (gaussianMomentKernel m v:ℂ) * (‖f' (t+v)‖:ℂ)) =
        fun t => (K t:ℂ) := by
      funext t
      unfold K
      simp only [← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
    rw [hke, moment_norm] at hh
    have hi : ∫ v in -T..T, ‖(gaussianMomentKernel m v:ℂ)‖ ≤ I := by
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      have hn (v : ℝ) : ‖(gaussianMomentKernel m v:ℂ)‖ = gaussianMomentKernel m v := by
        rw [Complex.norm_real, Real.norm_of_nonneg]
        unfold gaussianMomentKernel
        positivity
      simp_rw [hn]
      exact integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun _ => by unfold gaussianMomentKernel; positivity))
        (integrable_polynomial_gaussian m)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (sqrt_nonneg _)) (sqrt_nonneg _))
  have hP : normalizedSecondMoment P T ≤
      Cr*X+√2*Cl+M*(√2*I*normalizedSecondMoment f' (2*T)) := by
    unfold P
    have hhK' := Complex.continuous_ofReal.comp hK
    refine (moment_add_le hTp
      ((Complex.continuous_ofReal.comp hRc.norm).add continuous_const) (hhK'.const_mul _)).trans ?_
    refine add_le_add ((moment_add_le hTp
      (Complex.continuous_ofReal.comp hRc.norm) continuous_const).trans ?_) ?_
    · change normalizedSecondMoment (fun t => (‖R t‖:ℂ)) T +
        normalizedSecondMoment (fun _ => (Cl:ℂ)) T ≤ _
      rw [moment_norm, moment_const hTp, Complex.norm_real, Real.norm_of_nonneg hCl]
      exact add_le_add ((hright T hT).2) le_rfl
    · rw [moment_const_mul, Complex.norm_real, Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_left hKm hM
  refine (normalizedSecondMoment_le_mul hTp (inv_nonneg.mpr hJ.le) hf hPc hpoint).trans ?_
  refine (mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hJ.le)).trans ?_
  change ‖jump‖⁻¹ * (Cr*X+√2*Cl+Cl*T^(b*y+A.degree*(σ'-1/2))*
      (√2*I*normalizedSecondMoment f' (2*T))) ≤
    C*X+C+C*T^(b*y+A.degree*(σ'-1/2))*normalizedSecondMoment f' (2*T)
  let Z := T^(b*y+A.degree*(σ'-1/2)) * normalizedSecondMoment f' (2*T)
  have hM₂ : 0 ≤ normalizedSecondMoment f' (2*T) := sqrt_nonneg _
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hJi : 0 ≤ ‖jump‖⁻¹ := inv_nonneg.mpr hJ.le
  have e₁ : 0 ≤ √2*Cl := mul_nonneg (sqrt_nonneg 2) hCl
  have e₂ : 0 ≤ Cl*√2*I := mul_nonneg (mul_nonneg hCl (sqrt_nonneg 2)) hI
  have h₁ : ‖jump‖⁻¹*Cr ≤ C := by
    unfold C
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) hJi
  have h₂ : ‖jump‖⁻¹*(√2*Cl) ≤ C := by
    unfold C
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) hJi
  have h₃ : ‖jump‖⁻¹*(Cl*√2*I) ≤ C := by
    unfold C
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) hJi
  calc
    _ = (‖jump‖⁻¹*Cr)*X + ‖jump‖⁻¹*(√2*Cl) + (‖jump‖⁻¹*(Cl*√2*I))*Z := by dsimp [Z]; ring
    _ ≤ C*X+C+C*Z := add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ hX) h₂)
        (mul_le_mul_of_nonneg_right h₃ hZ)
    _ = _ := by dsimp [Z]; ring

theorem moment_power_bound {N : ℝ → ℝ} {C κ δ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hrec : ∀ T : ℝ, 2 ≤ T → N T ≤ C * T^κ + C * T^(-δ) * N (2*T))
    (hstart : ∃ A b : ℝ, 0 ≤ A ∧ 0 ≤ b ∧ ∀ T : ℝ, 2 ≤ T → N T ≤ A * T ^ b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 2 ≤ T → N T ≤ D * T^κ := by
  let M (T : ℝ) := N T * T^(-κ)
  have hk (T : ℝ) (hT : 0 < T) : M T * T^κ = N T := by
    dsimp [M]
    rw [mul_assoc, ← rpow_add hT, neg_add_cancel, rpow_zero, mul_one]
  have hrec' (T : ℝ) (hT : 2 ≤ T) : M T ≤ C*2^κ + C*2^κ * T^(-δ) * M (2*T) := by
    have hT₀ : 0 < T := by linarith
    have h2 : (2*T)^κ = 2^κ*T^κ := mul_rpow (by norm_num) hT₀.le
    have hTk : 0 < T^κ := rpow_pos_of_pos hT₀ _
    have hN := hrec T hT
    rw [← hk (2*T) (by linarith), h2] at hN
    have h1 : C ≤ C*2^κ := le_mul_of_one_le_right hC (one_le_rpow (by norm_num) hκ)
    have hmul : M T * T^κ ≤ (C*2^κ + C*2^κ * T^(-δ) * M (2*T)) * T^κ := by
      rw [hk T hT₀]
      refine hN.trans ?_
      have : C * T^κ ≤ C*2^κ*T^κ := mul_le_mul_of_nonneg_right h1 hTk.le
      nlinarith
    exact le_of_mul_le_mul_right hmul hTk
  obtain ⟨A, b, hA, hb, hbound⟩ := hstart
  have hstart' : ∃ A b : ℝ, 0 ≤ A ∧ 0 ≤ b ∧ ∀ T : ℝ, 2 ≤ T → M T ≤ A * T ^ b := by
    refine ⟨A, b, hA, hb, fun T hT => ?_⟩
    have hT₀ : 0 < T := by linarith
    have hle : T^(-κ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hNT := hbound T hT
    dsimp [M]
    by_cases hN : 0 ≤ N T
    · calc
        N T * T^(-κ) ≤ N T * 1 := mul_le_mul_of_nonneg_left hle hN
        _ ≤ A * T^b := by linarith
    · push Not at hN
      have : N T * T^(-κ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hN.le (by positivity)
      linarith [mul_nonneg hA (rpow_nonneg hT₀.le b)]
  obtain ⟨D, hD, hDb⟩ := secondMoment_bounded (mul_nonneg hC (by positivity)) hδ hrec' hstart'
  refine ⟨D, hD, fun T hT => ?_⟩
  have hT₀ : 0 < T := by linarith
  rw [← hk T hT₀]
  exact mul_le_mul_of_nonneg_right (hDb T hT) (by positivity)

end Selberg
