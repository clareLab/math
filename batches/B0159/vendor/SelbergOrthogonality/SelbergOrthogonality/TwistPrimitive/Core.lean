module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Core

theorem term_taylor {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f1 x) x) {S₂ : ℝ}
    (hlip : ∀ a b, |f1 a - f1 b| ≤ S₂ * |a - b|) (x d : ℝ) :
    |f (x + d) - f x - f1 x * d| ≤ S₂ * d ^ 2 := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope f f1 (by linarith : x + d < x)
      (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
    have hne : x - (x + d) ≠ 0 := by linarith
    have e : f (x + d) - f x = f1 ξ * d := by
      rw [eq_div_iff hne] at he
      linarith
    rw [e, ← sub_mul, abs_mul]
    have h1 : |f1 ξ - f1 x| ≤ S₂ * |d| := by
      refine (hlip ξ x).trans ?_
      have : |ξ - x| ≤ |d| := by
        rw [abs_of_neg hd, abs_of_neg (by linarith [hξ.2])]
        linarith [hξ.1]
      have hS : 0 ≤ S₂ := by
        have := hlip 1 0
        have h' : 0 ≤ S₂ * |(1 : ℝ) - 0| := (abs_nonneg _).trans this
        simpa using h'
      exact mul_le_mul_of_nonneg_left this hS
    calc |f1 ξ - f1 x| * |d| ≤ S₂ * |d| * |d| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = S₂ * d ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  · subst hd
    simp
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope f f1 (by linarith : x < x + d)
      (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
    have hne : x + d - x ≠ 0 := by linarith
    have e : f (x + d) - f x = f1 ξ * d := by
      rw [eq_div_iff hne] at he
      linarith
    rw [e, ← sub_mul, abs_mul]
    have h1 : |f1 ξ - f1 x| ≤ S₂ * |d| := by
      refine (hlip ξ x).trans ?_
      have : |ξ - x| ≤ |d| := by
        rw [abs_of_pos hd, abs_of_pos (by linarith [hξ.1])]
        linarith [hξ.2]
      have hS : 0 ≤ S₂ := by
        have := hlip 1 0
        have h' : 0 ≤ S₂ * |(1 : ℝ) - 0| := (abs_nonneg _).trans this
        simpa using h'
      exact mul_le_mul_of_nonneg_left this hS
    calc |f1 ξ - f1 x| * |d| ≤ S₂ * |d| * |d| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = S₂ * d ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

theorem sum_taylor {ι : Type*} (I : Finset ι) {w : ι → ℝ} (hw : ∀ n, |w n| ≤ 1)
    {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f1 x) x) {S₂ : ℝ}
    (hlip : ∀ a b, |f1 a - f1 b| ≤ S₂ * |a - b|) (x d : ι → ℝ) :
    |∑ n ∈ I, w n * (f (x n + d n) - f (x n)) - ∑ n ∈ I, w n * (f1 (x n) * d n)| ≤
      S₂ * ∑ n ∈ I, d n ^ 2 := by
  have hS : 0 ≤ S₂ := by
    have := hlip 1 0
    have h' : 0 ≤ S₂ * |(1 : ℝ) - 0| := (abs_nonneg _).trans this
    simpa using h'
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [← mul_sub, abs_mul]
  calc |w n| * |f (x n + d n) - f (x n) - f1 (x n) * d n| ≤ 1 * (S₂ * d n ^ 2) :=
        mul_le_mul (hw n) (term_taylor hf hlip (x n) (d n)) (abs_nonneg _) zero_le_one
    _ = S₂ * d n ^ 2 := one_mul _

theorem pair_lower {ι : Type*} [DecidableEq ι] (I : Finset ι) {w : ι → ℝ}
    (hw : ∀ n, w n = 0 ∨ w n = 1) {a b : ι} (hab : a ≠ b) (ha : a ∈ I) (hb : b ∈ I)
    (hpair : w a + w b = 1) {g ψ P : ι → ℝ} {S₁ ε₀ Pm Pp : ℝ}
    (hg : ∀ n ∈ I, |g n| ≤ S₁) (hga : 3 / 4 ≤ g a) (hgb : 3 / 4 ≤ g b)
    (hP : ∀ n ∈ I, Pm ≤ P n ∧ P n ≤ Pp) (hPm : 0 < Pm)
    (htwo : ∑ n ∈ I, |ψ n - ((if n = a then 1 else 0) - (if n = b then 1 else 0))| ≤ ε₀) :
    3 / 4 / Pp - S₁ * ε₀ / Pm ≤ |∑ n ∈ I, w n * g n * ψ n / P n| := by
  set t : ι → ℝ := fun n => (if n = a then 1 else 0) - (if n = b then 1 else 0) with ht
  have hsplit : ∑ n ∈ I, w n * g n * ψ n / P n =
      ∑ n ∈ I, w n * g n * t n / P n + ∑ n ∈ I, w n * g n * (ψ n - t n) / P n := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    have := (hP n ‹_›).1
    field_simp
    ring
  have hmain : ∑ n ∈ I, w n * g n * t n / P n = w a * g a / P a - w b * g b / P b := by
    have e : ∀ n, w n * g n * t n / P n =
        (if n = a then w a * g a / P a else 0) - (if n = b then w b * g b / P b else 0) := by
      intro n
      simp only [ht]
      by_cases h1 : n = a
      · subst h1
        simp [hab]
      · by_cases h2 : n = b
        · subst h2
          simp [h1, neg_div]
        · simp [h1, h2]
    simp_rw [e]
    rw [sum_sub_distrib, sum_ite_eq' I a, sum_ite_eq' I b]
    simp only [ha, hb, ↓reduceIte]
  have hPp : 0 < Pp := hPm.trans_le ((hP a ha).1.trans (hP a ha).2)
  have hmain_abs : 3 / 4 / Pp ≤ |w a * g a / P a - w b * g b / P b| := by
    have hPa := hP a ha
    have hPb := hP b hb
    have hPa0 : 0 < P a := hPm.trans_le hPa.1
    have hPb0 : 0 < P b := hPm.trans_le hPb.1
    rcases hw a with h | h
    · have hb1 : w b = 1 := by linarith
      rw [h, hb1, zero_mul, zero_div, zero_sub, one_mul, abs_neg,
        abs_of_pos (div_pos (by linarith) hPb0)]
      exact div_le_div₀ (by linarith) hgb hPb0 hPb.2
    · have hb0 : w b = 0 := by linarith
      rw [h, hb0, zero_mul, zero_div, sub_zero, one_mul,
        abs_of_pos (div_pos (by linarith) hPa0)]
      exact div_le_div₀ (by linarith) hga hPa0 hPa.2
  have herr : |∑ n ∈ I, w n * g n * (ψ n - t n) / P n| ≤ S₁ * ε₀ / Pm := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hS₁ : 0 ≤ S₁ := (abs_nonneg _).trans (hg a ha)
    calc ∑ n ∈ I, |w n * g n * (ψ n - t n) / P n| ≤ ∑ n ∈ I, S₁ / Pm * |ψ n - t n| := by
          refine sum_le_sum fun n hn => ?_
          have hPn := hP n hn
          have hPn0 : 0 < P n := hPm.trans_le hPn.1
          have hwn : |w n| ≤ 1 := by rcases hw n with h | h <;> simp [h]
          rw [abs_div, abs_mul, abs_mul, abs_of_pos hPn0, div_eq_mul_inv, div_eq_mul_inv]
          have h1 : |w n| * |g n| ≤ S₁ := by
            calc |w n| * |g n| ≤ 1 * S₁ :=
                  mul_le_mul hwn (hg n hn) (abs_nonneg _) zero_le_one
              _ = S₁ := one_mul _
          have h2 : (P n)⁻¹ ≤ Pm⁻¹ := inv_anti₀ hPm hPn.1
          calc |w n| * |g n| * |ψ n - t n| * (P n)⁻¹ ≤ S₁ * |ψ n - t n| * Pm⁻¹ :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2
                  (inv_nonneg.2 hPn0.le) (mul_nonneg hS₁ (abs_nonneg _))
            _ = S₁ * Pm⁻¹ * |ψ n - t n| := by ring
      _ = S₁ / Pm * ∑ n ∈ I, |ψ n - t n| := by rw [mul_sum]
      _ ≤ S₁ / Pm * ε₀ := mul_le_mul_of_nonneg_left htwo (div_nonneg hS₁ hPm.le)
      _ = S₁ * ε₀ / Pm := by ring
  rw [hsplit, hmain]
  have := abs_sub_abs_le_abs_sub (w a * g a / P a - w b * g b / P b)
    (-(∑ n ∈ I, w n * g n * (ψ n - t n) / P n))
  rw [abs_neg, sub_neg_eq_add] at this
  linarith

theorem core_bound (I C : Finset ℤ) (hCI : C ⊆ I) {w : ℤ → ℝ} (hw : ∀ n, w n = 0 ∨ w n = 1)
    {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f1 x) x) {S₁ S₂ : ℝ}
    (hlip : ∀ a b, |f1 a - f1 b| ≤ S₂ * |a - b|)
    {x Δ P e : ℤ → ℝ} {M : ℕ} {σ : Fin M → ℝ} {j : Fin M} (hj : ∀ k, |σ k| ≤ |σ j|)
    {ψ : ℤ → Fin M → ℝ} {Pm Pp τ X Sg lam s₀ ω ε₀ : ℝ} (hPm : 0 < Pm) (hX : 0 ≤ X)
    (hτ : 0 ≤ τ)
    (hP : ∀ n ∈ C, Pm ≤ P n ∧ P n ≤ Pp)
    (hresp : ∀ n ∈ C, P n * Δ n = -(∑ k, σ k * ψ n k) - e n)
    (he : ∀ n ∈ C, |e n| ≤ τ * |σ j|)
    (hcross : ∀ k, k ≠ j → ∑ n ∈ C, |f1 (x n)| * |ψ n k| ≤ X)
    (hsum1 : ∑ n ∈ C, |f1 (x n)| ≤ Sg)
    (hΔ : ∀ n ∈ C, |Δ n| ≤ lam * |σ j|) (hs₀ : |σ j| ≤ s₀)
    (hout : |∑ n ∈ I \ C, w n * (f (x n + Δ n) - f (x n))| ≤ ω * |σ j|)
    {a b : ℤ} (hab : a ≠ b) (ha : a ∈ C) (hb : b ∈ C) (hpair : w a + w b = 1)
    (hg : ∀ n ∈ C, |f1 (x n)| ≤ S₁) (hga : 3 / 4 ≤ f1 (x a)) (hgb : 3 / 4 ≤ f1 (x b))
    (htwo : ∑ n ∈ C, |ψ n j - ((if n = a then 1 else 0) - (if n = b then 1 else 0))| ≤ ε₀) :
    |σ j| * (3 / 4 / Pp - S₁ * ε₀ / Pm - M * X / Pm - τ * Sg / Pm -
        S₂ * C.card * lam ^ 2 * s₀ - ω) ≤
      |∑ n ∈ I, w n * (f (x n + Δ n) - f (x n))| := by
  have hS₂ : 0 ≤ S₂ := by
    have := hlip 1 0
    have h' : 0 ≤ S₂ * |(1 : ℝ) - 0| := (abs_nonneg _).trans this
    simpa using h'
  have hwn : ∀ n, |w n| ≤ 1 := fun n => by rcases hw n with h | h <;> simp [h]
  have hσ0 : 0 ≤ |σ j| := abs_nonneg _
  have hsplit : ∑ n ∈ I, w n * (f (x n + Δ n) - f (x n)) =
      ∑ n ∈ C, w n * (f (x n + Δ n) - f (x n)) +
        ∑ n ∈ I \ C, w n * (f (x n + Δ n) - f (x n)) := by
    rw [add_comm, sum_sdiff hCI]
  set G := ∑ n ∈ C, w n * (f1 (x n) * Δ n) with hG
  have htay := sum_taylor C hwn hf hlip x Δ
  have hsq : ∑ n ∈ C, Δ n ^ 2 ≤ C.card * lam ^ 2 * s₀ * |σ j| := by
    have hlam : ∀ n ∈ C, Δ n ^ 2 ≤ lam ^ 2 * s₀ * |σ j| := by
      intro n hn
      have h1 := hΔ n hn
      have hl : 0 ≤ lam * |σ j| := (abs_nonneg _).trans h1
      calc Δ n ^ 2 = |Δ n| ^ 2 := (sq_abs _).symm
        _ ≤ (lam * |σ j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = lam ^ 2 * |σ j| * |σ j| := by ring
        _ ≤ lam ^ 2 * s₀ * |σ j| := by
          apply mul_le_mul_of_nonneg_right _ hσ0
          exact mul_le_mul_of_nonneg_left hs₀ (sq_nonneg _)
    calc ∑ n ∈ C, Δ n ^ 2 ≤ ∑ n ∈ C, lam ^ 2 * s₀ * |σ j| := sum_le_sum hlam
      _ = C.card * lam ^ 2 * s₀ * |σ j| := by rw [sum_const, nsmul_eq_mul]; ring
  set A₀ := ∑ n ∈ C, w n * f1 (x n) * ψ n j / P n with hA₀
  have hA₀low := pair_lower C hw hab ha hb hpair (g := fun n => f1 (x n)) (ψ := fun n => ψ n j)
    hg hga hgb hP hPm htwo
  have hdev : |G + σ j * A₀| ≤ |σ j| * (M * X / Pm + τ * Sg / Pm) := by
    have e1 : G + σ j * A₀ = ∑ n ∈ C, w n * f1 (x n) *
        (-(∑ k ∈ univ.erase j, σ k * ψ n k) - e n) / P n := by
      rw [hG, hA₀, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hPn : 0 < P n := hPm.trans_le (hP n hn).1
      have hr := hresp n hn
      rw [← add_sum_erase _ _ (mem_univ j)] at hr
      field_simp
      linear_combination (w n * f1 (x n)) * hr
    rw [e1]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ n ∈ C, |w n * f1 (x n) * (-(∑ k ∈ univ.erase j, σ k * ψ n k) - e n) / P n| ≤
        (|f1 (x n)| * ∑ k ∈ univ.erase j, |σ j| * |ψ n k| + |f1 (x n)| * (τ * |σ j|)) / Pm := by
      intro n hn
      have hPn : 0 < P n := hPm.trans_le (hP n hn).1
      rw [abs_div, abs_of_pos hPn]
      have hnum : |w n * f1 (x n) * (-(∑ k ∈ univ.erase j, σ k * ψ n k) - e n)| ≤
          |f1 (x n)| * ∑ k ∈ univ.erase j, |σ j| * |ψ n k| + |f1 (x n)| * (τ * |σ j|) := by
        rw [abs_mul, abs_mul]
        have h1 : |-(∑ k ∈ univ.erase j, σ k * ψ n k) - e n| ≤
            ∑ k ∈ univ.erase j, |σ j| * |ψ n k| + τ * |σ j| := by
          refine (abs_sub _ _).trans (add_le_add ?_ (he n hn))
          rw [abs_neg]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hj k) (abs_nonneg _)
        calc |w n| * |f1 (x n)| * |-(∑ k ∈ univ.erase j, σ k * ψ n k) - e n|
            ≤ 1 * |f1 (x n)| * (∑ k ∈ univ.erase j, |σ j| * |ψ n k| + τ * |σ j|) := by
              gcongr
              exact hwn n
          _ = _ := by ring
      calc |w n * f1 (x n) * (-(∑ k ∈ univ.erase j, σ k * ψ n k) - e n)| / P n
          ≤ (|f1 (x n)| * ∑ k ∈ univ.erase j, |σ j| * |ψ n k| + |f1 (x n)| * (τ * |σ j|)) / P n :=
            div_le_div_of_nonneg_right hnum hPn.le
        _ ≤ _ := by
          apply div_le_div_of_nonneg_left _ hPm (hP n hn).1
          positivity
    refine (sum_le_sum hterm).trans ?_
    rw [← Finset.sum_div, sum_add_distrib]
    have hc1 : ∑ n ∈ C, |f1 (x n)| * ∑ k ∈ univ.erase j, |σ j| * |ψ n k| ≤ |σ j| * (M * X) := by
      have e2 : ∑ n ∈ C, |f1 (x n)| * ∑ k ∈ univ.erase j, |σ j| * |ψ n k| =
          ∑ k ∈ univ.erase j, |σ j| * ∑ n ∈ C, |f1 (x n)| * |ψ n k| := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => sum_congr rfl fun n _ => by ring
      rw [e2]
      calc ∑ k ∈ univ.erase j, |σ j| * ∑ n ∈ C, |f1 (x n)| * |ψ n k|
          ≤ ∑ k ∈ univ.erase j, |σ j| * X :=
            sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hcross k (ne_of_mem_erase hk)) hσ0
        _ = ((univ.erase j).card : ℝ) * (|σ j| * X) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ M * (|σ j| * X) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hσ0 hX)
          have : (univ.erase j).card ≤ M := by
            calc (univ.erase j).card ≤ (univ : Finset (Fin M)).card := card_erase_le
              _ = M := by simp
          exact_mod_cast this
        _ = |σ j| * (M * X) := by ring
    have hc2 : ∑ n ∈ C, |f1 (x n)| * (τ * |σ j|) ≤ |σ j| * (τ * Sg) := by
      rw [← sum_mul]
      calc (∑ n ∈ C, |f1 (x n)|) * (τ * |σ j|) ≤ Sg * (τ * |σ j|) :=
            mul_le_mul_of_nonneg_right hsum1 (mul_nonneg hτ hσ0)
        _ = |σ j| * (τ * Sg) := by ring
    calc (∑ n ∈ C, |f1 (x n)| * ∑ k ∈ univ.erase j, |σ j| * |ψ n k| +
          ∑ n ∈ C, |f1 (x n)| * (τ * |σ j|)) / Pm
        ≤ (|σ j| * (M * X) + |σ j| * (τ * Sg)) / Pm :=
          div_le_div_of_nonneg_right (add_le_add hc1 hc2) hPm.le
      _ = |σ j| * (M * X / Pm + τ * Sg / Pm) := by field_simp
  have hGlow : |σ j| * (3 / 4 / Pp - S₁ * ε₀ / Pm) - |σ j| * (M * X / Pm + τ * Sg / Pm) ≤ |G| := by
    have h1 : |σ j| * (3 / 4 / Pp - S₁ * ε₀ / Pm) ≤ |σ j * A₀| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hA₀low hσ0
    have h2 : |σ j * A₀| ≤ |G| + |G + σ j * A₀| := by
      have := abs_sub (G + σ j * A₀) G
      rw [add_sub_cancel_left] at this
      linarith
    linarith
  rw [hsplit]
  have h3 : |∑ n ∈ C, w n * (f (x n + Δ n) - f (x n))| ≥ |G| - S₂ * (C.card * lam ^ 2 * s₀ * |σ j|) := by
    have := abs_sub_abs_le_abs_sub (∑ n ∈ C, w n * (f (x n + Δ n) - f (x n))) G
    have h4 : |G| - |∑ n ∈ C, w n * (f (x n + Δ n) - f (x n))| ≤ S₂ * ∑ n ∈ C, Δ n ^ 2 := by
      have := abs_sub_abs_le_abs_sub G (∑ n ∈ C, w n * (f (x n + Δ n) - f (x n)))
      rw [abs_sub_comm] at this
      linarith
    have h5 := mul_le_mul_of_nonneg_left hsq hS₂
    linarith
  have h6 := abs_add_le (∑ n ∈ C, w n * (f (x n + Δ n) - f (x n)) +
    ∑ n ∈ I \ C, w n * (f (x n + Δ n) - f (x n))) (-∑ n ∈ I \ C, w n * (f (x n + Δ n) - f (x n)))
  rw [add_neg_cancel_right, abs_neg] at h6
  nlinarith

end Selberg.Core
