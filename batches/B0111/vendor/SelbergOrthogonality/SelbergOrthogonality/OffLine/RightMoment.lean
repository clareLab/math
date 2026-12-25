module

public import SelbergOrthogonality.OffLine.Smoothing
public import SelbergOrthogonality.OffLine.DirichletMoment

@[expose] public section

noncomputable section

open Finset MeasureTheory Real Set

namespace Selberg

def CoeffMass (a : Coeff) (α : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ j : ℕ,
    ∑ n ∈ degreeDyadicInterval j, ‖a n‖^2 ≤ C * ((2:ℝ)^j)^(α+η)

theorem Ramanujan.coeffMass {a : Coeff} (ha : Ramanujan a) : CoeffMass a 1 := by
  intro η hη
  obtain ⟨C,hC⟩ := ha (η/2) (by positivity)
  have hC₀ : 0 ≤ C := by
    have h := (norm_nonneg (a 1)).trans (hC 1)
    simpa using h
  refine ⟨2*C^2*2^η, fun j => ?_⟩
  let M := (2:ℝ)^j
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM₀ := zero_lt_one.trans_le hM
  have hcard : ((degreeDyadicInterval j).card : ℝ) = M := by
    unfold degreeDyadicInterval
    rw [Nat.card_Ico, pow_succ]
    push_cast [M]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hterm (n : ℕ) (hn : n ∈ degreeDyadicInterval j) : ‖a n‖^2 ≤ C^2*(2*M)^η := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hn
    have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hn₂ : (n:ℝ) ≤ 2*M := by
      have : (n:ℝ) < ((2^(j+1) : ℕ) : ℝ) := by exact_mod_cast h₂
      push_cast at this
      dsimp [M]
      rw [pow_succ] at this
      linarith
    calc
      ‖a n‖^2 ≤ (C*(n:ℝ)^(η/2))^2 := pow_le_pow_left₀ (norm_nonneg _) (hC n) 2
      _ = C^2*(n:ℝ)^η := by
        rw [mul_pow, ← rpow_natCast ((n:ℝ)^(η/2)), ← rpow_mul hn₀]
        norm_num
      _ ≤ C^2*(2*M)^η := mul_le_mul_of_nonneg_left (rpow_le_rpow hn₀ hn₂ hη.le) (sq_nonneg _)
  calc
    _ ≤ ∑ n ∈ degreeDyadicInterval j, C^2*(2*M)^η := sum_le_sum hterm
    _ = M*(C^2*(2^η*M^η)) := by
      rw [sum_const, nsmul_eq_mul, hcard, mul_rpow (by norm_num) hM₀.le]
    _ ≤ M*(C^2*(2^η*M^η))*2 := le_mul_of_one_le_right (by positivity) (by norm_num)
    _ = _ := by
      change _ = 2*C^2*2^η*M^(1+η)
      rw [rpow_add hM₀, rpow_one]
      ring

theorem smoothing_series_moment {a : Coeff} (hR : Ramanujan a)
    {σ b γ η r₁ : ℝ} (hσ₀ : 0 < σ) (hb : 0 ≤ b) (hη : 0 < η)
    (hr₁ : 0 < r₁) (hr₁' : r₁ < 1) (hρ : γ/2 - σ ≤ r₁)
    (hr : 0 < γ/2 - σ + 1/2 + η) (hr' : γ/2 - σ + 1/2 + η < 1)
    {Ca : ℝ} (hmass : ∀ j, ∑ n ∈ degreeDyadicInterval j, ‖a n‖^2 ≤ Ca * ((2:ℝ)^j)^γ)
    (j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ T ≥ (2:ℝ),
      let u := log (T^b)
      let f := fun t => ∑' n : ℕ, LSeries.term a (line σ t) n *
        gaussianSmoothingCoefficient j (u-log (n:ℝ))
      Continuous f ∧
      (∀ t, Summable (fun n : ℕ => LSeries.term a (line σ t) n *
        gaussianSmoothingCoefficient j (u-log (n:ℝ)))) ∧
      normalizedSecondMoment f T ≤ C * ((T^b)^r₁ + √(T⁻¹)*(T^b)^(γ/2-σ+1/2+η)) := by
  obtain ⟨A₀,hA⟩ := hR (σ/2) (by positivity)
  have hA₀ : 0 ≤ A₀ := by simpa using (norm_nonneg (a 1)).trans (hA 1)
  have hCa : 0 ≤ Ca := by
    have h := hmass 0
    simp only [pow_zero, one_rpow, mul_one] at h
    exact (sum_nonneg (fun n _ => sq_nonneg ‖a n‖)).trans h
  obtain ⟨B,hB,hBs⟩ := gaussianSmoothingCoefficient_bound j
  obtain ⟨Cs,hCs,hser⟩ := dirichletSeries_moment hr₁ hr₁' hρ hη hr hr'
  refine ⟨B*√Ca*Cs, by positivity, fun T hT => ?_⟩
  let Q := T^b
  let u := log Q
  let c (n : ℕ) := LSeries.term a (σ:ℂ) n * gaussianSmoothingCoefficient j (u-log (n:ℝ))
  let f (t : ℝ) := ∑' n : ℕ, c n * Complex.exp (((log (n:ℝ):ℂ)*Complex.I)*(t:ℂ))
  have hT₀ : 0 < T := by linarith
  have hQ : 1 ≤ Q := one_le_rpow (by linarith) hb
  have hQ₀ := zero_lt_one.trans_le hQ
  have hc₀ : c 0 = 0 := by simp [c, LSeries.term_zero]
  have hcn (n : ℕ) (hn : n ≠ 0) : ‖c n‖ ≤ ‖a n‖*(n:ℝ)^(-σ)*(B*min 1 (Q/n)) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hX : exp (u-log (n:ℝ)) = Q/n := by dsimp [u]; rw [exp_sub, exp_log hQ₀, exp_log hn']
    unfold c
    rw [norm_mul, LSeries.norm_term_eq, Complex.ofReal_re, ite_eq_right hn, rpow_neg hn'.le,
      ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((hBs _).trans_eq (by rw [hX])) (by positivity)
  have hc (n : ℕ) : ‖c n‖ ≤ (A₀*B)*(n:ℝ)^(-(σ/2))*min 1 (Q/n) := by
    by_cases hn : n = 0
    · simp [hn, hc₀]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine (hcn n hn).trans ?_
    have he : ‖a n‖*(n:ℝ)^(-σ) ≤ A₀*(n:ℝ)^(-(σ/2)) := by
      refine (mul_le_mul_of_nonneg_right (hA n) (by positivity)).trans_eq ?_
      rw [mul_assoc, ← rpow_add hn']
      ring_nf
    calc
      _ = (‖a n‖*(n:ℝ)^(-σ))*(B*min 1 (Q/n)) := rfl
      _ ≤ (A₀*(n:ℝ)^(-(σ/2)))*(B*min 1 (Q/n)) :=
        mul_le_mul_of_nonneg_right he (mul_nonneg hB (le_min zero_le_one (by positivity)))
      _ = _ := by ring
  have hsc := taperedDirichlet_summable (by positivity : 0 < σ/2) hQ₀ (by positivity) hc₀ hc
  have hblock (k : ℕ) : ∑ n ∈ degreeDyadicInterval k, ‖c n‖^2 ≤
      ((B*√Ca) * min 1 (Q/(2:ℝ)^k) * ((2:ℝ)^k)^(γ/2-σ))^2 := by
    let M := (2:ℝ)^k
    have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
    have hM₀ := zero_lt_one.trans_le hM
    have hw : 0 ≤ min 1 (Q/M) := le_min zero_le_one (by positivity)
    have hterm (n : ℕ) (hn : n ∈ degreeDyadicInterval k) :
        ‖c n‖^2 ≤ (B*min 1 (Q/M)*M^(-σ))^2 * ‖a n‖^2 := by
      obtain ⟨h₁,_⟩ := Finset.mem_Ico.mp hn
      have hn₁ : M ≤ n := by dsimp [M]; exact_mod_cast h₁
      have hn0 : n ≠ 0 := by
        intro h0
        rw [h0] at hn₁
        simp at hn₁
        linarith
      have hn' : 0 < (n:ℝ) := hM₀.trans_le hn₁
      have h₁' : (n:ℝ)^(-σ) ≤ M^(-σ) := rpow_le_rpow_of_nonpos hM₀ hn₁ (by linarith)
      have h₂' : min 1 (Q/n) ≤ min 1 (Q/M) :=
        min_le_min le_rfl (div_le_div_of_nonneg_left hQ₀.le hM₀ hn₁)
      have hb' : ‖c n‖ ≤ (B*min 1 (Q/M)*M^(-σ)) * ‖a n‖ := by
        refine (hcn n hn0).trans ?_
        calc
          _ = ‖a n‖*((n:ℝ)^(-σ)*(B*min 1 (Q/n))) := by ring
          _ ≤ ‖a n‖*(M^(-σ)*(B*min 1 (Q/M))) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            exact mul_le_mul h₁' (mul_le_mul_of_nonneg_left h₂' hB)
              (mul_nonneg hB (le_min zero_le_one (by positivity))) (by positivity)
          _ = _ := by ring
      calc
        ‖c n‖^2 ≤ ((B*min 1 (Q/M)*M^(-σ)) * ‖a n‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb' 2
        _ = _ := by ring
    calc
      _ ≤ ∑ n ∈ degreeDyadicInterval k, (B*min 1 (Q/M)*M^(-σ))^2 * ‖a n‖^2 := sum_le_sum hterm
      _ = (B*min 1 (Q/M)*M^(-σ))^2 * ∑ n ∈ degreeDyadicInterval k, ‖a n‖^2 := by rw [mul_sum]
      _ ≤ (B*min 1 (Q/M)*M^(-σ))^2 * (Ca * M^γ) :=
        mul_le_mul_of_nonneg_left (hmass k) (sq_nonneg _)
      _ = _ := by
        have hγ : (M^(γ/2-σ))^2 = (M^(-σ))^2 * M^γ := by
          rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul hM₀.le, ← rpow_mul hM₀.le,
            ← rpow_add hM₀]
          congr 1
          push_cast
          ring
        change _ = (B * √Ca * min 1 (Q / M) * M ^ (γ / 2 - σ)) ^ 2
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt hCa, hγ]
        ring
  have hnorm (n : ℕ) (t : ℝ) :
      ‖c n*Complex.exp (((log (n:ℝ):ℂ)*Complex.I)*(t:ℂ))‖ = ‖c n‖ := by
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, exp_zero, mul_one]
  have fh : Continuous f :=
    continuous_tsum (fun _ => by fun_prop) hsc (fun n t => (hnorm n t).le)
  have heq (t : ℝ) (n : ℕ) : LSeries.term a (line σ t) n *
      gaussianSmoothingCoefficient j (u-log (n:ℝ)) =
      c n * Complex.exp (((log (n:ℝ):ℂ)*Complex.I)*(-t:ℝ)) := by
    rw [line, series_term_shift]
    unfold c
    have he : (↑(log (n:ℝ)) : ℂ)*Complex.I*↑(-t) =
      -↑(log (n:ℝ))* (↑t*Complex.I) := by push_cast; ring
    rw [he, mul_right_comm]
  have hfEq : (fun t => ∑' n, LSeries.term a (line σ t) n *
      gaussianSmoothingCoefficient j (u-log (n:ℝ))) = fun t => f (-t) :=
    funext (fun t => tsum_congr (heq t))
  refine ⟨?_, (fun t => ?_), ?_⟩
  · change Continuous (fun t => ∑' n, LSeries.term a (line σ t) n *
      gaussianSmoothingCoefficient j (u-log (n:ℝ)))
    rw [hfEq]
    exact fh.comp continuous_neg
  · change Summable (fun n => LSeries.term a (line σ t) n *
      gaussianSmoothingCoefficient j (u-log (n:ℝ)))
    simp_rw [heq]
    exact (hsc.congr (fun n => (hnorm n (-t)).symm)).of_norm
  · change normalizedSecondMoment (fun t => ∑' n, LSeries.term a (line σ t) n *
      gaussianSmoothingCoefficient j (u-log (n:ℝ))) T ≤ _
    rw [hfEq, normalizedSecondMoment_neg_time]
    have h := hser (B*√Ca) Q T (by positivity) hQ hT₀ c hc₀ hsc hblock
    refine h.trans_eq ?_
    ring

end Selberg
