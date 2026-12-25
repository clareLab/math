module

public import SelbergOrthogonality.Boundary.PrimeSeries
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

open Filter Topology Complex Set LSeries

namespace Selberg.Boundary

def freq (m : ℕ) : ℝ := Real.exp (((Denumerable.eqv ℚ).symm m : ℚ) : ℝ)

theorem freq_pos (m : ℕ) : 0 < freq m := Real.exp_pos _

theorem freq_injective : Function.Injective freq := by
  intro a b h
  have h1 : (((Denumerable.eqv ℚ).symm a : ℚ) : ℝ) = (((Denumerable.eqv ℚ).symm b : ℚ) : ℝ) :=
    Real.exp_injective h
  exact (Denumerable.eqv ℚ).symm.injective (by exact_mod_cast h1)

theorem freq_rat (q : ℚ) : freq (Denumerable.eqv ℚ q) = Real.exp q := by
  simp [freq]

theorem freq_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ m, a < freq m ∧ freq m < b := by
  have hb : 0 < b := ha.trans_lt hab
  rcases ha.lt_or_eq with ha' | ha'
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (Real.log_lt_log ha' hab)
    refine ⟨Denumerable.eqv ℚ q, ?_, ?_⟩ <;> rw [freq_rat]
    · calc a = Real.exp (Real.log a) := (Real.exp_log ha').symm
        _ < _ := Real.exp_lt_exp.mpr hq1
    · calc Real.exp q < Real.exp (Real.log b) := Real.exp_lt_exp.mpr hq2
        _ = b := Real.exp_log hb
  · obtain ⟨q, hq⟩ := exists_rat_lt (Real.log b)
    refine ⟨Denumerable.eqv ℚ q, ?_, ?_⟩ <;> rw [freq_rat]
    · rw [← ha']
      exact Real.exp_pos _
    · calc Real.exp q < Real.exp (Real.log b) := Real.exp_lt_exp.mpr hq
        _ = b := Real.exp_log hb

def heights : Set ℝ := {h | ∃ m, h = freq m ∨ h = -freq m}

theorem heights_dense : Dense heights := by
  apply dense_of_exists_between
  intro a b hab
  by_cases hb : 0 < b
  · obtain ⟨m, h1, h2⟩ := freq_between (le_max_right a 0) (max_lt hab hb)
    exact ⟨freq m, ⟨m, Or.inl rfl⟩, (le_max_left a 0).trans_lt h1, h2⟩
  · push Not at hb
    obtain ⟨m, h1, h2⟩ := freq_between (neg_nonneg.mpr hb) (neg_lt_neg hab)
    exact ⟨-freq m, ⟨m, Or.inr rfl⟩, by linarith, by linarith⟩

def weight (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m / (1000 * (1 + freq m))

theorem weight_pos (m : ℕ) : 0 < weight m := by
  unfold weight
  have := freq_pos m
  positivity

theorem weight_le (m : ℕ) : weight m ≤ (1 / 2 : ℝ) ^ m / 1000 := by
  unfold weight
  have := freq_pos m
  apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
  nlinarith

theorem weight_mul_freq_le (m : ℕ) : weight m * freq m ≤ (1 / 2 : ℝ) ^ m / 1000 := by
  unfold weight
  have := freq_pos m
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h2 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  nlinarith

theorem summable_geom_thousand : Summable fun m : ℕ => (1 / 2 : ℝ) ^ m / 1000 :=
  (summable_geometric_two).div_const 1000

theorem tsum_geom_thousand : ∑' m : ℕ, (1 / 2 : ℝ) ^ m / 1000 = 1 / 500 := by
  rw [tsum_div_const, tsum_geometric_two]
  norm_num

theorem summable_weight : Summable weight :=
  summable_geom_thousand.of_nonneg_of_le (fun m => (weight_pos m).le) weight_le

theorem summable_weight_freq : Summable fun m => weight m * freq m :=
  summable_geom_thousand.of_nonneg_of_le
    (fun m => (mul_pos (weight_pos m) (freq_pos m)).le) weight_mul_freq_le

theorem tsum_weight_le : ∑' m, weight m ≤ 1 / 500 := by
  rw [← tsum_geom_thousand]
  exact Summable.tsum_le_tsum weight_le summable_weight summable_geom_thousand

theorem tsum_weight_freq_le : ∑' m, weight m * freq m ≤ 1 / 500 := by
  rw [← tsum_geom_thousand]
  exact Summable.tsum_le_tsum weight_mul_freq_le summable_weight_freq summable_geom_thousand

theorem summable_cos_terms (v : ℝ) : Summable fun m => weight m * Real.cos (freq m * v) :=
  summable_weight.of_norm_bounded fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos m)]
    exact mul_le_of_le_one_right (weight_pos m).le (Real.abs_cos_le_one _)

def Wfun (v : ℝ) : ℝ := 1 / 50 + ∑' m, weight m * Real.cos (freq m * v)

theorem abs_cos_tsum_le (v : ℝ) : |∑' m, weight m * Real.cos (freq m * v)| ≤ 1 / 500 := by
  refine (norm_tsum_le_tsum_norm (summable_cos_terms v).norm).trans ?_
  refine (Summable.tsum_le_tsum (fun m => ?_) (summable_cos_terms v).norm summable_weight).trans
    tsum_weight_le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos m)]
  exact mul_le_of_le_one_right (weight_pos m).le (Real.abs_cos_le_one _)

theorem Wfun_gt (v : ℝ) : 1 / 100 < Wfun v := by
  have := (abs_le.mp (abs_cos_tsum_le v)).1
  unfold Wfun
  linarith

theorem Wfun_lt (v : ℝ) : Wfun v < 3 / 100 := by
  have := (abs_le.mp (abs_cos_tsum_le v)).2
  unfold Wfun
  linarith

theorem Wfun_pos (v : ℝ) : 0 < Wfun v := by
  linarith [Wfun_gt v]

theorem Wfun_lipschitz (a b : ℝ) : |Wfun a - Wfun b| ≤ 1 / 500 * |a - b| := by
  have he : Wfun a - Wfun b = ∑' m, (weight m * Real.cos (freq m * a) -
      weight m * Real.cos (freq m * b)) := by
    unfold Wfun
    rw [Summable.tsum_sub (summable_cos_terms a) (summable_cos_terms b)]
    ring
  have hle : ∀ m, ‖weight m * Real.cos (freq m * a) - weight m * Real.cos (freq m * b)‖ ≤
      weight m * freq m * |a - b| := by
    intro m
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (weight_pos m), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (weight_pos m).le
    have := Real.abs_cos_sub_cos_le (freq m * a) (freq m * b)
    calc |Real.cos (freq m * a) - Real.cos (freq m * b)| ≤ |freq m * a - freq m * b| :=
          (Real.abs_cos_sub_cos_le _ _)
      _ = freq m * |a - b| := by rw [← mul_sub, abs_mul, abs_of_pos (freq_pos m)]
  have hs : Summable fun m => weight m * freq m * |a - b| := summable_weight_freq.mul_right _
  rw [he]
  refine (norm_tsum_le_tsum_norm (hs.of_norm_bounded hle).norm).trans ?_
  refine (Summable.tsum_le_tsum hle (hs.of_norm_bounded hle).norm hs).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right tsum_weight_freq_le (abs_nonneg _)

def Wcoef (n : ℕ) : ℂ := if n.Prime then (Wfun (Real.log n) : ℂ) else 0

theorem cpow_shift_sum {n : ℕ} (hn : n ≠ 0) (ξ : ℝ) (s : ℂ) :
    1 / (n : ℂ) ^ (s - ξ * I) + 1 / (n : ℂ) ^ (s + ξ * I) =
      2 * (Real.cos (ξ * Real.log n) : ℂ) / (n : ℂ) ^ s := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [cpow_sub _ _ hn', cpow_add _ _ hn']
  have e1 : (n : ℂ) ^ ((ξ : ℂ) * I) = exp (((ξ * Real.log n : ℝ) : ℂ) * I) := by
    rw [cpow_def_of_ne_zero hn', ← natCast_log]
    push_cast
    ring_nf
  have hA : (n : ℂ) ^ ((ξ : ℂ) * I) ≠ 0 := by
    rw [e1]
    exact exp_ne_zero _
  have hS : (n : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn')
  have e2 : (2 : ℂ) * (Real.cos (ξ * Real.log n) : ℂ) =
      (n : ℂ) ^ ((ξ : ℂ) * I) + ((n : ℂ) ^ ((ξ : ℂ) * I))⁻¹ := by
    rw [ofReal_cos, two_cos, e1, ← exp_neg]
    ring_nf
  rw [e2]
  field_simp

theorem term_Wcoef (s : ℂ) (n : ℕ) :
    term Wcoef s n = (1 / 50) * term primeInd s n + ∑' m, ((weight m / 2 : ℝ) : ℂ) *
      (term primeInd (s - freq m * I) n + term primeInd (s + freq m * I) n) := by
  by_cases hp : n.Prime
  · have hn : n ≠ 0 := hp.ne_zero
    simp only [term_of_ne_zero hn, Wcoef, primeInd, ite_eq_left hp]
    have hpt : ∀ m, ((weight m / 2 : ℝ) : ℂ) * (1 / (n : ℂ) ^ (s - freq m * I) +
        1 / (n : ℂ) ^ (s + freq m * I)) =
        ((weight m * Real.cos (freq m * Real.log n) : ℝ) : ℂ) / (n : ℂ) ^ s := by
      intro m
      rw [cpow_shift_sum hn]
      push_cast
      ring
    simp only [hpt]
    rw [tsum_div_const, ← ofReal_tsum, Wfun]
    push_cast
    ring
  · simp [term_def, Wcoef, primeInd, hp]

theorem norm_term_primeInd_shift (s : ℂ) (v : ℝ) (n : ℕ) :
    ‖term primeInd (s + v * I) n‖ = ‖term primeInd s n‖ := by
  simp [norm_term_eq]

theorem norm_term_primeInd_shift' (s : ℂ) (v : ℝ) (n : ℕ) :
    ‖term primeInd (s - v * I) n‖ = ‖term primeInd s n‖ := by
  simp [norm_term_eq]

theorem lseriesSummable_primeInd {s : ℂ} (hs : 1 < s.re) : LSeriesSummable primeInd s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_primeInd.trans_lt (by exact_mod_cast hs))

theorem Wseries_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries Wcoef s = (1 / 50) * LSeries primeInd s + ∑' m, ((weight m / 2 : ℝ) : ℂ) *
      (LSeries primeInd (s - freq m * I) + LSeries primeInd (s + freq m * I)) := by
  set F : ℕ → ℕ → ℂ := fun n m => ((weight m / 2 : ℝ) : ℂ) *
    (term primeInd (s - freq m * I) n + term primeInd (s + freq m * I) n)
  have hP := lseriesSummable_primeInd hs
  have hbound : ∀ x : ℕ × ℕ, ‖Function.uncurry F x‖ ≤ ‖term primeInd s x.1‖ * weight x.2 := by
    rintro ⟨n, m⟩
    simp only [Function.uncurry, F]
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos (weight_pos m))]
    have := norm_add_le (term primeInd (s - freq m * I) n) (term primeInd (s + freq m * I) n)
    rw [norm_term_primeInd_shift, norm_term_primeInd_shift'] at this
    nlinarith [weight_pos m, norm_nonneg (term primeInd s n)]
  have hsum : Summable (Function.uncurry F) :=
    Summable.of_norm_bounded (hP.norm.mul_of_nonneg summable_weight (fun _ => norm_nonneg _)
      (fun m => (weight_pos m).le)) hbound
  have hrow : ∀ n, Summable (F n) := fun n => hsum.prod_factor n
  have hcol : ∀ m, Summable fun n => F n m := fun m => hsum.prod_symm.prod_factor m
  have hrows : Summable fun n => ∑' m, F n m := hsum.prod
  unfold LSeries
  rw [tsum_congr (term_Wcoef s), Summable.tsum_add (hP.mul_left _) hrows, tsum_mul_left,
    ← hsum.tsum_comm]
  congr 1
  refine tsum_congr fun m => ?_
  simp only [F]
  have h1 : LSeriesSummable primeInd (s - freq m * I) := lseriesSummable_primeInd (by simpa using hs)
  have h2 : LSeriesSummable primeInd (s + freq m * I) := lseriesSummable_primeInd (by simpa using hs)
  rw [tsum_mul_left, Summable.tsum_add h1 h2]

theorem norm_primeSeries_le {σ : ℝ} (hσ : 1 < σ) (v : ℝ) :
    ‖LSeries primeInd ((σ : ℂ) + v * I)‖ ≤ (LSeries primeInd σ).re := by
  have hs := lseriesSummable_primeInd (s := (σ : ℂ)) (by simpa using hσ)
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · exact hs.norm.congr fun n => (norm_term_primeInd_shift _ _ _).symm
  · rw [LSeries, Complex.re_tsum hs]
    refine le_of_eq (tsum_congr fun n => ?_)
    rw [norm_term_primeInd_shift]
    rw [term_def]
    split
    · simp
    · simp only [primeInd]
      split
      · rw [← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg _), ← ofReal_one, ← ofReal_div,
          norm_real, ofReal_re, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · simp

theorem primeSeries_re_pos {σ : ℝ} (hσ : 1 < σ) : 0 < (LSeries primeInd σ).re := by
  rw [primeSeries_re_eq hσ]
  have hs : Summable fun n : ℕ => if n.Prime then (n : ℝ) ^ (-σ) else 0 :=
    (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).of_nonneg_of_le
      (fun n => by split <;> positivity) (fun n => by split <;> [exact le_rfl; positivity])
  refine hs.tsum_pos (fun n => by split <;> positivity) 2 ?_
  simp only [Nat.prime_two, ite_true]
  positivity

theorem bounded_div_tendsto_zero {f S : ℝ → ℝ} {C : ℝ}
    (hf : ∀ᶠ σ in 𝓝[>] (1 : ℝ), |f σ| ≤ C) (hS : Tendsto S (𝓝[>] 1) atTop) :
    Tendsto (fun σ => f σ / S σ) (𝓝[>] 1) (𝓝 0) := by
  have h0 : Tendsto (fun σ => C / S σ) (𝓝[>] 1) (𝓝 0) := tendsto_const_nhds.div_atTop hS
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hf, hS.eventually_gt_atTop 0] with σ h1 h2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h2]
  exact div_le_div_of_nonneg_right h1 h2.le

theorem primeSeries_div_tendsto_zero {v : ℝ} (hv : v ≠ 0) :
    Tendsto (fun σ : ℝ => (LSeries primeInd ((σ : ℂ) + v * I)).re / (LSeries primeInd σ).re)
      (𝓝[>] 1) (𝓝 0) := by
  obtain ⟨C, hC⟩ := primeSeries_bounded hv
  refine bounded_div_tendsto_zero (C := C) ?_ primeSeries_re_tendsto
  have h2 : ∀ᶠ σ in 𝓝[>] (1 : ℝ), σ < 2 := nhdsWithin_le_nhds (gt_mem_nhds one_lt_two)
  filter_upwards [self_mem_nhdsWithin, h2] with σ h1 h2
  exact (abs_re_le_norm _).trans (hC σ h1 h2.le)

theorem Wseries_re_tendsto {h : ℝ} (hh : h ∈ heights) :
    Tendsto (fun σ : ℝ => (LSeries Wcoef ((σ : ℂ) + h * I)).re) (𝓝[>] 1) atTop := by
  obtain ⟨l, hl⟩ := hh
  set S : ℝ → ℝ := fun σ => (LSeries primeInd σ).re
  set Pv : ℝ → ℝ → ℂ := fun v σ => LSeries primeInd ((σ : ℂ) + v * I)
  have hS := primeSeries_re_tendsto
  have hPS : ∀ σ : ℝ, Pv 0 σ = LSeries primeInd σ := fun σ => by simp [Pv]
  have hne : ∀ m, m ≠ l → h - freq m ≠ 0 ∧ h + freq m ≠ 0 := by
    intro m hm
    have hfm := freq_pos m
    have hfl := freq_pos l
    have hd : freq m ≠ freq l := fun he => hm (freq_injective he)
    rcases hl with rfl | rfl
    · exact ⟨sub_ne_zero.mpr (Ne.symm hd), by linarith⟩
    · refine ⟨by linarith, fun he => hd ?_⟩
      linarith
  set a : ℝ → ℕ → ℝ := fun σ m =>
    (((weight m / 2 : ℝ) : ℂ) * (Pv (h - freq m) σ + Pv (h + freq m) σ)).re
  set c : ℝ → ℕ → ℝ := fun σ m => if m = l then weight l / 2 * S σ else 0
  set g : ℝ → ℕ → ℝ := fun σ m => (a σ m - c σ m) / S σ
  have ha : ∀ σ : ℝ, 1 < σ → ∀ m,
      ‖((weight m / 2 : ℝ) : ℂ) * (Pv (h - freq m) σ + Pv (h + freq m) σ)‖ ≤ weight m * S σ := by
    intro σ hσ m
    have hw := weight_pos m
    have hn1 := norm_primeSeries_le hσ (h - freq m)
    have hn2 := norm_primeSeries_le hσ (h + freq m)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hw)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (half_pos hw).le).trans ?_
    simp only [Pv, S] at hn1 hn2 ⊢
    nlinarith
  have hc : ∀ σ : ℝ, 1 < σ → ∀ m, |c σ m| ≤ weight m * S σ := by
    intro σ hσ m
    have hSpos : 0 < S σ := primeSeries_re_pos hσ
    simp only [c]
    split
    · next he =>
      subst he
      rw [abs_of_pos (by have := weight_pos m; positivity)]
      nlinarith [weight_pos m]
    · rw [abs_zero]
      exact (mul_pos (weight_pos m) hSpos).le
  have hlim : ∀ m, Tendsto (fun σ => g σ m) (𝓝[>] 1) (𝓝 0) := by
    intro m
    by_cases hm : m = l
    · subst hm
      have hv : ∃ v : ℝ, v ≠ 0 ∧ ∀ σ : ℝ, (Pv (h - freq m) σ + Pv (h + freq m) σ) =
          LSeries primeInd σ + Pv v σ := by
        rcases hl with rfl | rfl
        · refine ⟨2 * freq m, by linarith [freq_pos m], fun σ => ?_⟩
          rw [sub_self, hPS, ← two_mul]
        · refine ⟨-(2 * freq m), by linarith [freq_pos m], fun σ => ?_⟩
          rw [neg_add_cancel, hPS, add_comm, show -freq m - freq m = -(2 * freq m) by ring]
      obtain ⟨v, hv0, hv⟩ := hv
      have ht := (primeSeries_div_tendsto_zero hv0).const_mul (weight m / 2)
      rw [mul_zero] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [g, a, c, ↓reduceIte, hv σ]
      rw [re_ofReal_mul, add_re]
      simp only [S, Pv]
      ring
    · obtain ⟨h1, h2⟩ := hne m hm
      have ht := ((primeSeries_div_tendsto_zero h1).add
        (primeSeries_div_tendsto_zero h2)).const_mul (weight m / 2)
      rw [add_zero, mul_zero] at ht
      refine ht.congr' (Eventually.of_forall fun σ => ?_)
      simp only [g, a, c, hm, ↓reduceIte, sub_zero, re_ofReal_mul, add_re, Pv, S]
      ring
  have hdom : ∀ᶠ σ in 𝓝[>] (1 : ℝ), ∀ m, ‖g σ m‖ ≤ 2 * weight m := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ m
    have hSpos : 0 < S σ := primeSeries_re_pos hσ
    have h1 : |a σ m| ≤ weight m * S σ := (abs_re_le_norm _).trans (ha σ hσ m)
    have h2 := hc σ hσ m
    simp only [g, Real.norm_eq_abs, abs_div, abs_of_pos hSpos]
    rw [div_le_iff₀ hSpos]
    have := abs_sub (a σ m) (c σ m)
    linarith
  have hsumg := tendsto_tsum_of_dominated_convergence (summable_weight.mul_left 2) hlim hdom
  simp only [tsum_zero] at hsumg
  have hh0 : h ≠ 0 := by
    rcases hl with rfl | rfl
    · exact (freq_pos l).ne'
    · exact neg_ne_zero.mpr (freq_pos l).ne'
  have hfirst := (primeSeries_div_tendsto_zero hh0).const_mul (1 / 50)
  rw [mul_zero] at hfirst
  have htot := hfirst.add hsumg
  rw [add_zero] at htot
  have hwl := weight_pos l
  have hev := htot.eventually (lt_mem_nhds (show -(weight l / 4) < 0 by linarith))
  have hlow : Tendsto (fun σ => weight l / 4 * S σ) (𝓝[>] 1) atTop :=
    hS.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [hev, self_mem_nhdsWithin] with σ hσ hσ1
  have hσ1' : 1 < σ := hσ1
  have hSpos : 0 < S σ := primeSeries_re_pos hσ1'
  have hsre : 1 < ((σ : ℂ) + h * I).re := by simpa using hσ1'
  have hAs : Summable fun m =>
      ((weight m / 2 : ℝ) : ℂ) * (Pv (h - freq m) σ + Pv (h + freq m) σ) :=
    (summable_weight.mul_right (S σ)).of_norm_bounded (ha σ hσ1')
  have has : Summable (a σ) := Complex.reCLM.summable hAs
  have hcs : Summable (c σ) := (hasSum_ite_eq l (weight l / 2 * S σ)).summable
  have hW := Wseries_eq hsre
  have hshift : ∀ m, ((weight m / 2 : ℝ) : ℂ) * (LSeries primeInd (((σ : ℂ) + h * I) - freq m * I) +
      LSeries primeInd (((σ : ℂ) + h * I) + freq m * I)) =
      ((weight m / 2 : ℝ) : ℂ) * (Pv (h - freq m) σ + Pv (h + freq m) σ) := by
    intro m
    simp only [Pv]
    congr 3 <;> push_cast <;> ring
  rw [tsum_congr hshift] at hW
  have hWre : (LSeries Wcoef ((σ : ℂ) + h * I)).re = (1 / 50) * (Pv h σ).re + ∑' m, a σ m := by
    rw [hW, add_re, Complex.re_tsum hAs]
    have h50 : (1 / 50 : ℂ) = ((1 / 50 : ℝ) : ℂ) := by push_cast; ring
    rw [h50, re_ofReal_mul]
  have hgsum : ∑' m, g σ m = (∑' m, a σ m - weight l / 2 * S σ) / S σ := by
    simp only [g]
    rw [tsum_div_const, Summable.tsum_sub has hcs, tsum_ite_eq]
  simp only [hgsum] at hσ
  have key : (1 / 50) * (Pv h σ).re + ∑' m, a σ m = S σ * ((1 / 50) * ((Pv h σ).re / S σ) +
      (∑' m, a σ m - weight l / 2 * S σ) / S σ) + weight l / 2 * S σ := by
    field_simp
    ring
  rw [hWre, key]
  have := mul_lt_mul_of_pos_left hσ hSpos
  simp only [Pv, S] at this ⊢
  nlinarith

end Selberg.Boundary
