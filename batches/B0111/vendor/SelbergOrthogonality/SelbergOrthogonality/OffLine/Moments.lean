module

public import SelbergOrthogonality.OffLine.MeanSquare
public import SelbergOrthogonality.Factorization
public import SelbergOrthogonality.Products

@[expose] public section

noncomputable section

open Finset MeasureTheory Real Set

namespace Selberg

theorem CoeffMass.mono {a : Coeff} {α α' : ℝ} (h : CoeffMass a α) (hα : α ≤ α') :
    CoeffMass a α' := by
  intro η hη
  obtain ⟨C,hC⟩ := h η hη
  refine ⟨max C 0, fun j => (hC j).trans ?_⟩
  exact mul_le_mul (le_max_left _ _)
    (rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith))
    (by positivity) (le_max_right _ _)

theorem offline_right_terms {T d α σ ζ ε : ℝ} (hT : 1 ≤ T) (hd : 0 ≤ d) (hζ : 0 < ζ)
    (hζ₁ : ζ ≤ 1) (hζε : ζ*(d+2) ≤ ε/4) (hρ : (α+ζ)/2-σ+1/2+ζ < 1) :
    (T^(d/2+ζ))^ζ + √(T⁻¹)*(T^(d/2+ζ))^((α+ζ)/2-σ+1/2+ζ) ≤
      2 * T^(max 0 (d*(1+α-2*σ)/4-1/2) + ε) := by
  have hT₀ : 0 < T := by linarith
  have he₀ : 0 ≤ max 0 (d*(1+α-2*σ)/4-1/2) := le_max_left _ _
  have he₁ : d*(1+α-2*σ)/4-1/2 ≤ max 0 (d*(1+α-2*σ)/4-1/2) := le_max_right _ _
  have hdζ : 0 ≤ d*ζ := mul_nonneg hd hζ.le
  have hε : 0 < ε := by nlinarith
  have h₁ : (T^(d/2+ζ))^ζ ≤ T^(max 0 (d*(1+α-2*σ)/4-1/2) + ε) := by
    rw [← rpow_mul hT₀.le]
    apply rpow_le_rpow_of_exponent_le hT
    nlinarith [mul_nonneg hζ.le (sub_nonneg.mpr hζ₁)]
  have h₂ : √(T⁻¹)*(T^(d/2+ζ))^((α+ζ)/2-σ+1/2+ζ) ≤
      T^(max 0 (d*(1+α-2*σ)/4-1/2) + ε) := by
    rw [← rpow_mul hT₀.le, sqrt_eq_rpow, inv_rpow hT₀.le, ← rpow_neg hT₀.le, ← rpow_add hT₀]
    apply rpow_le_rpow_of_exponent_le hT
    have hkey : (d/2+ζ)*((α+ζ)/2-σ+1/2+ζ) =
        d*(1+α-2*σ)/4 + 3*(d*ζ)/4 + ζ*((α+ζ)/2-σ+1/2+ζ) := by ring
    have h3 : ζ*((α+ζ)/2-σ+1/2+ζ) ≤ ζ := by nlinarith
    linarith
  linarith

theorem Continuation.offline_moment {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) (ha : a 1 = 1) (hR : Ramanujan a)
    {α σ ε : ℝ} (hα : CoeffMass a α) (hα₁ : α ≤ 1) (hσ₀ : 1/2 < σ) (hσ₁ : σ < 1)
    (hασ : 2*σ-1 ≤ α) (hε : 0 < ε) :
    ∃ D ≥ (0:ℝ), ∀ T ≥ (2:ℝ),
      normalizedSecondMoment (fun t => value m g (line σ t)) T ≤
        D * T^(max 0 (A.degree*(1+α-2*σ)/4-1/2) + ε) := by
  have hd : 0 ≤ A.degree := A.degree_nonneg
  let ζ := min (1/8) (ε/(4*(A.degree+2)))
  have hζ : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζ₁ : ζ ≤ 1/8 := min_le_left _ _
  have hζε : ζ*(A.degree+2) ≤ ε/4 := by
    have := min_le_right (1/8:ℝ) (ε/(4*(A.degree+2)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨Ca,hCa⟩ := hα ζ hζ
  obtain ⟨C,hC,hrec⟩ := h.offline_recurrence ha hR (σ := σ) (σ' := σ) (b := A.degree/2+ζ)
    (γ := α+ζ) (η := ζ) (r₁ := ζ) (by linarith) hσ₁ hσ₀.le hσ₁ (by linarith) (by positivity)
    hζ hζ (by linarith) (by linarith) (by linarith) (by linarith) hCa
  have he : 0 ≤ max 0 (A.degree*(1+α-2*σ)/4-1/2) + ε := add_nonneg (le_max_left _ _) hε.le
  obtain ⟨k,hk⟩ := h.vertical_polynomial ha (σ := σ) hσ₁.ne
  let N := fun T => normalizedSecondMoment (fun t => value m g (line σ t)) T
  have hrec' : ∀ T : ℝ, 2 ≤ T → N T ≤ (3*C) * T^(max 0 (A.degree*(1+α-2*σ)/4-1/2) + ε) +
      (3*C) * T^(-((2*σ-1)*ζ)) * N (2*T) := by
    intro T hT
    have hT₁ : 1 ≤ T := by linarith
    have hTκ : 1 ≤ T^(max 0 (A.degree*(1+α-2*σ)/4-1/2) + ε) := one_le_rpow hT₁ he
    have hX := offline_right_terms (α := α) (σ := σ) hT₁ hd hζ (by linarith) hζε (by linarith)
    have hN : 0 ≤ N (2*T) := sqrt_nonneg _
    have hl : (A.degree/2+ζ)*(1-σ-σ)+A.degree*(σ-1/2) = -((2*σ-1)*ζ) := by ring
    have hr := hrec T hT
    rw [hl] at hr
    have h1 := mul_le_mul_of_nonneg_left hX hC
    have h2 := le_mul_of_one_le_right hC hTκ
    have h3 : 0 ≤ C * T^(-((2*σ-1)*ζ)) * N (2*T) := by positivity
    change N T ≤ _ + _ + C * T^(-((2*σ-1)*ζ)) * N (2*T) at hr
    linarith
  obtain ⟨D,hD,hDb⟩ := moment_power_bound (by positivity) he
    (mul_pos (by linarith) hζ) hrec' (hk.polynomial_secondMoment (h.continuous_vertical hσ₁.ne))
  exact ⟨D, hD, hDb⟩

theorem Continuation.half_moment {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) (ha : a 1 = 1) (hR : Ramanujan a)
    {α ε : ℝ} (hα : CoeffMass a α) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε : 0 < ε) :
    ∃ D ≥ (0:ℝ), ∀ T ≥ (2:ℝ),
      normalizedSecondMoment (fun t => value m g (line (1/2) t)) T ≤
        D * T^(max 0 (A.degree*(1+α-2*(1/2))/4-1/2) + ε) := by
  have hd : 0 ≤ A.degree := A.degree_nonneg
  let ζ := min (1/8) (ε/(4*(A.degree+2)))
  have hζ : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζ₁ : ζ ≤ 1/8 := min_le_left _ _
  have hζε : ζ*(A.degree+2) ≤ ε/4 := by
    have := min_le_right (1/8:ℝ) (ε/(4*(A.degree+2)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let δ := min (α/2) (min (1/4) (ε/(4*(A.degree+1))))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδα : δ ≤ α/2 := min_le_left _ _
  have hδ₁ : δ ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ*(A.degree+1) ≤ ε/4 := by
    have := (min_le_right (α/2) _).trans (min_le_right (1/4:ℝ) (ε/(4*(A.degree+1))))
    change δ ≤ _ at this
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨D',hD',hD'b⟩ := h.offline_moment ha hR hα hα₁ (σ := 1/2+δ) (ε := ε/4)
    (by linarith) (by linarith) (by linarith) (by positivity)
  obtain ⟨Ca,hCa⟩ := hα ζ hζ
  obtain ⟨C,hC,hrec⟩ := h.offline_recurrence ha hR (σ := 1/2) (σ' := 1/2+δ)
    (b := A.degree/2+ζ) (γ := α+ζ) (η := ζ) (r₁ := ζ) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by positivity) hζ hζ (by linarith)
    (by linarith) (by linarith) (by linarith) hCa
  set e := max 0 (A.degree*(1+α-2*(1/2))/4-1/2) with he_def
  set e' := max 0 (A.degree*(1+α-2*(1/2+δ))/4-1/2) with he'_def
  have hee : e' ≤ e := max_le_max le_rfl (by nlinarith [mul_nonneg hd hδ.le])
  have he' : 0 ≤ e' := le_max_left _ _
  have he : 0 ≤ e := le_max_left _ _
  refine ⟨3*C + C*D'*2^(e'+ε/4), by positivity, fun T hT => ?_⟩
  have hT₀ : 0 < T := by linarith
  have hT₁ : 1 ≤ T := by linarith
  have hTκ : 1 ≤ T^(e+ε) := one_le_rpow hT₁ (by linarith)
  have hX := offline_right_terms (α := α) (σ := 1/2) hT₁ hd hζ (by linarith) hζε (by linarith)
  rw [← he_def] at hX
  have hN' := hD'b (2*T) (by linarith)
  have hl : (A.degree/2+ζ)*(1-(1/2+δ)-1/2)+A.degree*(1/2+δ-1/2) = δ*(A.degree/2-ζ) := by ring
  have hr := hrec T hT
  rw [hl] at hr
  have hpow : T^(δ*(A.degree/2-ζ)) * (2*T)^(e'+ε/4) ≤ 2^(e'+ε/4) * T^(e+ε) := by
    rw [mul_rpow (by norm_num) hT₀.le, mul_left_comm, ← rpow_add hT₀]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply rpow_le_rpow_of_exponent_le hT₁
    nlinarith [mul_nonneg hδ.le hζ.le, mul_nonneg hδ.le hd]
  have h1 := mul_le_mul_of_nonneg_left hX hC
  have h2 := le_mul_of_one_le_right hC hTκ
  have h3 : C * T^(δ*(A.degree/2-ζ)) *
      normalizedSecondMoment (fun t => value m g (line (1/2+δ) t)) (2*T) ≤
        C*D'*(2^(e'+ε/4) * T^(e+ε)) := by
    calc
      _ ≤ C * T^(δ*(A.degree/2-ζ)) * (D' * (2*T)^(e'+ε/4)) :=
        mul_le_mul_of_nonneg_left hN' (by positivity)
      _ = C*D'*(T^(δ*(A.degree/2-ζ)) * (2*T)^(e'+ε/4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

theorem Continuation.offline_moment_bound {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) (ha : a 1 = 1) (hR : Ramanujan a)
    {α σ ε : ℝ} (hα : CoeffMass a α) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hσ₀ : 1/2 ≤ σ) (hσ₁ : σ < 1) (hε : 0 < ε) :
    ∃ D ≥ (0:ℝ), ∀ T ≥ (2:ℝ),
      normalizedSecondMoment (fun t => value m g (line σ t)) T ≤
        D * T^(max 0 (A.degree*(1+α-2*σ)/4-1/2) + ε) := by
  rcases hσ₀.eq_or_lt with hσ | hσ
  · subst hσ
    exact h.half_moment ha hR hα hα₀ hα₁ hε
  · obtain ⟨D,hD,hDb⟩ := h.offline_moment ha hR (hα.mono (le_max_left α (2*σ-1)))
      (max_le hα₁ (by linarith)) hσ hσ₁ (le_max_right _ _) hε
    have hd : 0 ≤ A.degree := A.degree_nonneg
    have heq : max 0 (A.degree*(1+max α (2*σ-1)-2*σ)/4-1/2) =
        max 0 (A.degree*(1+α-2*σ)/4-1/2) := by
      rcases le_total (2*σ-1) α with hle | hle
      · rw [max_eq_left hle]
      · have h1 : A.degree*(1+(2*σ-1)-2*σ)/4-1/2 ≤ 0 := by nlinarith
        have h2 : A.degree*(1+α-2*σ)/4-1/2 ≤ 0 := by
          nlinarith [mul_nonneg hd (by linarith : (0:ℝ) ≤ 2*σ-1-α)]
        rw [max_eq_right hle, max_eq_left h1, max_eq_left h2]
    refine ⟨D, hD, fun T hT => ?_⟩
    rw [← heq]
    exact hDb T hT

theorem Continuation.offline_integral {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) (ha : a 1 = 1) (hR : Ramanujan a)
    {α σ ε : ℝ} (hα : CoeffMass a α) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hσ₀ : 1/2 ≤ σ) (hσ₁ : σ < 1) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in T..2*T, ‖value m g (line σ t)‖^2 ≤
        C * T^(max 1 (A.degree*(1+α-2*σ)/2) + ε) := by
  obtain ⟨D,hD,hDb⟩ := h.offline_moment_bound ha hR hα hα₀ hα₁ hσ₀ hσ₁ (half_pos hε)
  set e := max 0 (A.degree*(1+α-2*σ)/4-1/2) with he_def
  have he : 0 ≤ e := le_max_left _ _
  have hκ : max 1 (A.degree*(1+α-2*σ)/2) = 1 + 2*e := by
    rcases le_total 0 (A.degree*(1+α-2*σ)/4-1/2) with hle | hle
    · rw [he_def, max_eq_right hle, max_eq_right (by linarith)]
      ring
    · rw [he_def, max_eq_left hle, max_eq_left (by linarith)]
      ring
  refine ⟨D^2 * 2^(1+2*e+ε), fun T hT => ?_⟩
  have hT₀ : 0 < T := by linarith
  let f := fun t => value m g (line σ t)
  have hf : Continuous f := h.continuous_vertical hσ₁.ne
  have hsq : ∫ t in -(2*T)..2*T, ‖f t‖^2 = (2*T) * normalizedSecondMoment f (2*T) ^ 2 := by
    unfold normalizedSecondMoment
    rw [sq_sqrt (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)))]
    field_simp
  have hmono : ∫ t in T..2*T, ‖f t‖^2 ≤ ∫ t in -(2*T)..2*T, ‖f t‖^2 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (ae_of_all _ (fun _ => sq_nonneg _)) ((hf.norm.pow 2).intervalIntegrable _ _)
  have hN := hDb (2*T) (by linarith)
  have hN₀ : 0 ≤ normalizedSecondMoment f (2*T) := sqrt_nonneg _
  have hN2 : normalizedSecondMoment f (2*T) ^ 2 ≤ (D * (2*T)^(e+ε/2))^2 :=
    pow_le_pow_left₀ hN₀ hN 2
  have hp1 : ((2*T)^(e+ε/2))^2 = (2*T)^(2*e+ε) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hp2 : (2*T)^(1+2*e+ε) = (2*T)*(2*T)^(2*e+ε) := by
    rw [show 1+2*e+ε = 1+(2*e+ε) by ring, rpow_add (by positivity), rpow_one]
  have hp3 : (2*T)^(1+2*e+ε) = 2^(1+2*e+ε)*T^(1+2*e+ε) := mul_rpow (by norm_num) hT₀.le
  rw [hκ]
  calc
    ∫ t in T..2*T, ‖value m g (line σ t)‖^2 ≤ (2*T) * normalizedSecondMoment f (2*T) ^ 2 :=
      hmono.trans_eq hsq
    _ ≤ (2*T) * (D * (2*T)^(e+ε/2))^2 := mul_le_mul_of_nonneg_left hN2 (by positivity)
    _ = D^2 * ((2*T)*(2*T)^(2*e+ε)) := by rw [mul_pow, hp1]; ring
    _ = D^2 * 2^(1+2*e+ε) * T^(1+2*e+ε) := by rw [← hp2, hp3]; ring

theorem Continuation.rd_moments_line {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) (ha : a 1 = 1) (hR : Ramanujan a)
    {σ ε : ℝ} (hσ₀ : 1/2 ≤ σ) (hσ₁ : σ < 1) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in T..2*T, ‖value m g (line σ t)‖^2 ≤ C * T^(max 1 (A.degree*(1-σ)) + ε) := by
  obtain ⟨C,hC⟩ := h.offline_integral ha hR hR.coeffMass one_pos le_rfl hσ₀ hσ₁ hε
  refine ⟨C, fun T hT => ?_⟩
  have e : A.degree*(1+1-2*σ)/2 = A.degree*(1-σ) := by ring
  have hh := hC T hT
  rwa [e] at hh

theorem value_eq_of_series {a : Coeff} {m n : ℕ} {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (value m f s))
    (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (value n g s)) {s : ℂ} (hs : s ≠ 1) :
    value m f s = value n g s := by
  have hh : (fun z : ℂ => f z * (z-1)^n) = fun z : ℂ => g z * (z-1)^m := by
    apply entire_identity (by fun_prop) (by fun_prop) (z := 2)
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {z | 1 < z.re} by norm_num)] with s h
    have hn : s-1 ≠ 0 := sub_ne_zero.mpr (by
      change 1 < s.re at h
      intro h'; simp [h'] at h)
    exact (div_eq_div_iff (pow_ne_zero m hn) (pow_ne_zero n hn)).mp
      ((hfs s h).LSeries_eq.symm.trans (hgs s h).LSeries_eq)
  have hz : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  exact (div_eq_div_iff (pow_ne_zero m hz) (pow_ne_zero n hz)).mpr (congrFun hh s)

theorem product_exponent {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : 3 ≤ x + y) :
    1 + max 0 (x*(1+1-2*(1/2))/4-1/2) + max 0 (y*(1+1-2*(1/2))/4-1/2) ≤ (x+y+1)/4 := by
  rcases le_total 0 (x*(1+1-2*(1/2))/4-1/2) with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total 0 (y*(1+1-2*(1/2))/4-1/2) with h2 | h2
    · rw [max_eq_right h2]; linarith
    · rw [max_eq_left h2]; linarith
  · rw [max_eq_left h1]
    rcases le_total 0 (y*(1+1-2*(1/2))/4-1/2) with h2 | h2
    · rw [max_eq_right h2]; linarith
    · rw [max_eq_left h2]; linarith

theorem Continuation.rd_moments_product {a b c : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g)
    (hb : SelbergClass b) (hc : SelbergClass c) (hb₁ : b ≠ 1) (hc₁ : c ≠ 1)
    (habc : a = b * c) (hd : 3 ≤ A.degree) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in T..2*T, ‖value m g (line (1/2) t)‖ ≤ C * T^((A.degree+1)/4 + ε) := by
  subst habc
  have hbM := (member_iff_selbergClass b).mpr hb
  have hcM := (member_iff_selbergClass c).mpr hc
  obtain ⟨hb1,hbR,_,Bb,n,u,hu⟩ := hb
  obtain ⟨hc1,hcR,_,Bc,k,w,hw⟩ := hc
  have hbd : 1 ≤ Bb.degree := by
    have := degree_gap b hbM hb₁
    rwa [(hu.hasDegree hb1).eq] at this
  have hcd : 1 ≤ Bc.degree := by
    have := degree_gap c hcM hc₁
    rwa [(hw.hasDegree hc1).eq] at this
  have ha1 : (b*c) 1 = 1 := (hbM.mult.mul hcM.mult).map_one
  have hdeg : A.degree = Bb.degree + Bc.degree :=
    (h.hasDegree ha1).unique ((hu.hasDegree hb1).mul (hw.hasDegree hc1))
  obtain ⟨Db,hDb₀,hDb⟩ := hu.offline_moment_bound hb1 hbR hbR.coeffMass one_pos le_rfl
    (σ := 1/2) le_rfl (by norm_num) (half_pos hε)
  obtain ⟨Dc,hDc₀,hDc⟩ := hw.offline_moment_bound hc1 hcR hcR.coeffMass one_pos le_rfl
    (σ := 1/2) le_rfl (by norm_num) (half_pos hε)
  have hexp := product_exponent hbd hcd (by linarith)
  set eb := max 0 (Bb.degree*(1+1-2*(1/2))/4-1/2)
  set ec := max 0 (Bc.degree*(1+1-2*(1/2))/4-1/2)
  have heb : 0 ≤ eb := le_max_left _ _
  have hec : 0 ≤ ec := le_max_left _ _
  refine ⟨Db*Dc*2^(1+(eb+ε/2)+(ec+ε/2)), fun T hT => ?_⟩
  have hT₀ : 0 < T := by linarith
  have hT₁ : 1 ≤ T := by linarith
  have h2T : 0 < 2*T := by linarith
  let fb := fun t => value n u (line (1/2) t)
  let fc := fun t => value k w (line (1/2) t)
  have hfb : Continuous fb := hu.continuous_vertical (by norm_num)
  have hfc : Continuous fc := hw.continuous_vertical (by norm_num)
  have hval (t : ℝ) : value m g (line (1/2) t) = fb t * fc t := by
    have hs : line (1/2) t ≠ 1 := fun he => by
      have := congrArg Complex.re he
      norm_num at this
    rw [value_eq_of_series h.entire (hu.mul hw).entire h.series (hu.mul hw).series hs,
      value_mul]
  have hmono : ∫ t in T..2*T, ‖value m g (line (1/2) t)‖ ≤ ∫ t in -(2*T)..2*T, ‖fb t * fc t‖ := by
    simp_rw [hval]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (ae_of_all _ (fun _ => norm_nonneg _)) ((hfb.mul hfc).norm.intervalIntegrable _ _)
  have hcs := integral_norm_mul_le_secondMoment hfb hfc h2T
  have hNb := hDb (2*T) (by linarith)
  have hNc := hDc (2*T) (by linarith)
  have hNb₀ : 0 ≤ normalizedSecondMoment fb (2*T) := sqrt_nonneg _
  calc
    ∫ t in T..2*T, ‖value m g (line (1/2) t)‖ ≤
        2*T * normalizedSecondMoment fb (2*T) * normalizedSecondMoment fc (2*T) :=
      hmono.trans hcs
    _ ≤ 2*T * (Db*(2*T)^(eb+ε/2)) * (Dc*(2*T)^(ec+ε/2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hNb h2T.le) hNc (sqrt_nonneg _) (by positivity)
    _ = Db*Dc*(2*T)^(1+(eb+ε/2)+(ec+ε/2)) := by
      rw [show 1+(eb+ε/2)+(ec+ε/2) = 1+((eb+ε/2)+(ec+ε/2)) by ring, rpow_add h2T 1,
        rpow_add h2T (eb+ε/2), rpow_one]
      ring
    _ = Db*Dc*2^(1+(eb+ε/2)+(ec+ε/2))*T^(1+(eb+ε/2)+(ec+ε/2)) := by
      rw [mul_rpow (by norm_num) hT₀.le]
      ring
    _ ≤ Db*Dc*2^(1+(eb+ε/2)+(ec+ε/2))*T^((A.degree+1)/4 + ε) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hT₁ (by linarith))
        (by positivity)

end Selberg
