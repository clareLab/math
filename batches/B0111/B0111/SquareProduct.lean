module

public import B0111.EulerProduct
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

noncomputable section

namespace B0111

open Complex Finset

def logSquareLocalFactor (p : ℂ × ℂ) (z : ℂ) : ℂ :=
  -(log (1 - z ^ 2 * p.1 ^ 4) + log (1 - z ^ 2 * p.2 ^ 4))

theorem prod_one_sub_mul_eigenvaluesOfPair_sq (p : ℂ × ℂ) (z : ℂ) :
    ∏ j, (1 - z * eigenvaluesOfPair p j ^ 2) = (1 - z ^ 2 * p.1 ^ 4) * (1 - z ^ 2 * p.2 ^ 4) := by
  simp only [eigenvaluesOfPair, Fin.prod_univ_four]
  simp [mul_pow]
  ring

theorem one_sub_sq_mul_ne_zero {a z : ℂ} (ha : ‖a‖ = 1) (hz : ‖z‖ < 1) :
    1 - z ^ 2 * a ^ 4 ≠ 0 := by
  intro h
  have : z ^ 2 * a ^ 4 = 1 := (sub_eq_zero.mp h).symm
  have hn := congrArg norm this
  rw [norm_mul, norm_pow, norm_pow, ha, one_pow, mul_one, norm_one] at hn
  have : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  linarith

theorem exp_logSquareLocalFactor {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1) {z : ℂ}
    (hz : ‖z‖ < 1) :
    exp (logSquareLocalFactor p z) = (∏ j, (1 - z * eigenvaluesOfPair p j ^ 2))⁻¹ := by
  rw [prod_one_sub_mul_eigenvaluesOfPair_sq, logSquareLocalFactor, exp_neg, exp_add,
    exp_log (one_sub_sq_mul_ne_zero h1 hz), exp_log (one_sub_sq_mul_ne_zero h2 hz)]

theorem norm_logSquareLocalFactor_le {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1) {z : ℂ}
    (hz : ‖z‖ ^ 2 ≤ 1 / 2) : ‖logSquareLocalFactor p z‖ ≤ 3 * ‖z‖ ^ 2 := by
  have hb : ∀ a : ℂ, ‖a‖ = 1 → ‖log (1 - z ^ 2 * a ^ 4)‖ ≤ 3 / 2 * ‖z‖ ^ 2 := fun a ha => by
    have hn : ‖-(z ^ 2 * a ^ 4)‖ = ‖z‖ ^ 2 := by
      rw [norm_neg, norm_mul, norm_pow, norm_pow, ha, one_pow, mul_one]
    rw [sub_eq_add_neg, ← hn]
    exact norm_log_one_add_half_le_self (by rw [hn]; exact hz)
  rw [logSquareLocalFactor, norm_neg]
  calc ‖log (1 - z ^ 2 * p.1 ^ 4) + log (1 - z ^ 2 * p.2 ^ 4)‖ ≤
        ‖log (1 - z ^ 2 * p.1 ^ 4)‖ + ‖log (1 - z ^ 2 * p.2 ^ 4)‖ := norm_add_le _ _
    _ ≤ 3 / 2 * ‖z‖ ^ 2 + 3 / 2 * ‖z‖ ^ 2 := add_le_add (hb _ h1) (hb _ h2)
    _ = 3 * ‖z‖ ^ 2 := by ring

theorem differentiableAt_logSquareLocalFactor {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1)
    {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : ‖(N : ℂ) ^ (-s)‖ ^ 2 < 1) :
    DifferentiableAt ℂ (fun s => logSquareLocalFactor p ((N : ℂ) ^ (-s))) s := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (-s)) s :=
    differentiableAt_neg_iff.mpr differentiableAt_id |>.const_cpow (Or.inl hN0)
  have hlog : ∀ a : ℂ, ‖a‖ = 1 →
      DifferentiableAt ℂ (fun s : ℂ => log (1 - ((N : ℂ) ^ (-s)) ^ 2 * a ^ 4)) s := by
    intro a ha
    have hw : DifferentiableAt ℂ (fun s : ℂ => 1 - ((N : ℂ) ^ (-s)) ^ 2 * a ^ 4) s :=
      (differentiableAt_const _).sub ((hz.pow 2).mul_const _)
    refine hw.clog ?_
    show 1 - ((N : ℂ) ^ (-s)) ^ 2 * a ^ 4 ∈ slitPlane
    rw [sub_eq_add_neg]
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg, norm_mul, norm_pow, norm_pow, ha, one_pow, mul_one]
    exact hs
  exact ((hlog _ h1).add (hlog _ h2)).neg

theorem norm_natCast_pow_cpow_le {q : ℕ} (hq : 1 ≤ q) (d : ℕ) {s : ℂ} {σ : ℝ} (hσ : σ ≤ s.re) :
    ‖((q ^ d : ℕ) : ℂ) ^ (-s)‖ ≤ ((q : ℝ) ^ (-σ)) ^ d := by
  have hq0 : 0 < q ^ d := pow_pos (by omega) d
  rw [norm_natCast_cpow_of_pos hq0, neg_re]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  push_cast
  calc ((q : ℝ) ^ d) ^ (-s.re) ≤ ((q : ℝ) ^ d) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hq1) (by linarith)
    _ = ((q : ℝ) ^ (-σ)) ^ d := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), mul_comm]

variable {ι : Type*} [DecidableEq ι] {deg : ι → ℕ} {places : ℕ → Finset ι}
  (hmem : ∀ v d, v ∈ places d ↔ deg v = d) (hpos : ∀ v, 0 < deg v)
  {pair : ι → ℂ × ℂ} (h1 : ∀ v, ‖(pair v).1‖ = 1) (h2 : ∀ v, ‖(pair v).2‖ = 1)

include hmem hpos h1 h2 in
theorem exists_square_product {q : ℕ} (hq : 2 ≤ q)
    (hcard : ∀ d, ((places d).card : ℝ) ≤ 2 * (q : ℝ) ^ d) :
    ∃ L₂ : ℂ → ℂ, DifferentiableOn ℂ L₂ {s | 1 / 2 < s.re} ∧ ∀ s : ℂ, 1 / 2 < s.re →
      HasProd
        (fun v => (∏ j, (1 - ((q ^ deg v : ℕ) : ℂ) ^ (-s) * eigenvaluesOfPair (pair v) j ^ 2))⁻¹)
        (L₂ s) ∧ L₂ s ≠ 0 := by
  set F : ι → ℂ → ℂ := fun v s => logSquareLocalFactor (pair v) (((q ^ deg v : ℕ) : ℂ) ^ (-s))
    with hF
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  have key : ∀ σ : ℝ, 1 / 2 < σ →
      Summable (fun v => 3 * (((q : ℝ) ^ (-σ)) ^ 2) ^ deg v) ∧
      ∀ v s, σ ≤ s.re → ‖F v s‖ ≤ 3 * (((q : ℝ) ^ (-σ)) ^ 2) ^ deg v ∧
        ‖((q ^ deg v : ℕ) : ℂ) ^ (-s)‖ ^ 2 < 1 := by
    intro σ hσ
    set r := (q : ℝ) ^ (-σ) with hr
    have hr0 : 0 < r := by positivity
    have hr2 : r ^ 2 = (q : ℝ) ^ (-(2 * σ)) := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hqr : (q : ℝ) * r ^ 2 < 1 := by
      rw [hr2]
      have : (q : ℝ) * (q : ℝ) ^ (-(2 * σ)) = (q : ℝ) ^ (1 - 2 * σ) := by
        rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_neg (by positivity),
          div_eq_mul_inv]
      rw [this]
      exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
    have hr2le : r ^ 2 ≤ 1 / 2 := by
      have : (q : ℝ) * r ^ 2 ≤ 1 := hqr.le
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg r]
    refine ⟨(summable_pow_deg hmem hcard (by positivity) hqr).mul_left 3, fun v s hs => ?_⟩
    have hz := norm_natCast_pow_cpow_le (by omega : 1 ≤ q) (deg v) hs
    rw [← hr] at hz
    have hrd : (r ^ deg v) ^ 2 ≤ r ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_of_le_one (by positivity) (by nlinarith) (hpos v).ne'
    have hz2 : ‖((q ^ deg v : ℕ) : ℂ) ^ (-s)‖ ^ 2 ≤ (r ^ deg v) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz 2
    refine ⟨?_, by linarith⟩
    calc ‖F v s‖ ≤ 3 * ‖((q ^ deg v : ℕ) : ℂ) ^ (-s)‖ ^ 2 :=
          norm_logSquareLocalFactor_le (h1 v) (h2 v) (by linarith)
      _ ≤ 3 * (r ^ deg v) ^ 2 := by gcongr
      _ = 3 * (r ^ 2) ^ deg v := by ring
  refine ⟨fun s => exp (∑' v, F v s), ?_, fun s hs => ?_⟩
  · intro s0 hs0
    have hs0' : 1 / 2 < s0.re := hs0
    set σ := (1 / 2 + s0.re) / 2 with hσdef
    have hσ : 1 / 2 < σ := by linarith
    obtain ⟨hsum, hbound⟩ := key σ hσ
    set U := {s : ℂ | σ < s.re}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hs0U : s0 ∈ U := by
      show σ < s0.re
      linarith
    have hdiff : DifferentiableOn ℂ (fun s => ∑' v, F v s) U := by
      refine differentiableOn_tsum_of_summable_norm hsum (fun v s hs => ?_) hU
        fun v s hs => (hbound v s (le_of_lt hs)).1
      exact (differentiableAt_logSquareLocalFactor (h1 v) (h2 v) (pow_pos (by omega) _)
        (hbound v s (le_of_lt hs)).2).differentiableWithinAt
    exact ((hdiff.cexp).differentiableAt (hU.mem_nhds hs0U)).differentiableWithinAt
  · set σ := (1 / 2 + s.re) / 2 with hσdef
    have hσ : 1 / 2 < σ := by linarith
    obtain ⟨hsum, hbound⟩ := key σ hσ
    have hs': σ ≤ s.re := by linarith
    have hFs : Summable fun v => F v s :=
      Summable.of_norm_bounded hsum fun v => (hbound v s hs').1
    refine ⟨?_, exp_ne_zero _⟩
    have := hFs.hasSum.cexp
    convert this using 1
    funext v
    simp only [Function.comp_apply, hF]
    have hz : ‖((q ^ deg v : ℕ) : ℂ) ^ (-s)‖ < 1 := by
      have := (hbound v s hs').2
      nlinarith [norm_nonneg (((q ^ deg v : ℕ) : ℂ) ^ (-s))]
    rw [exp_logSquareLocalFactor (h1 v) (h2 v) hz]

end B0111
