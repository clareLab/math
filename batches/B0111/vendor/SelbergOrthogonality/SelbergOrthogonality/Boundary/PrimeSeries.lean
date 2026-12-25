module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

noncomputable section

open Filter Topology Complex Set LSeries ArithmeticFunction
open scoped LSeries.notation

namespace Selberg.Boundary

def primeInd (n : ℕ) : ℂ := if n.Prime then 1 else 0

def primeLog (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0

def nonPrimeLog (n : ℕ) : ℂ := if n.Prime then 0 else (Λ n : ℂ)

theorem primeInd_norm_le (n : ℕ) : ‖primeInd n‖ ≤ 1 := by
  unfold primeInd
  split <;> simp

theorem abscissa_primeInd : abscissaOfAbsConv primeInd ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => primeInd_norm_le n⟩

theorem logMul_primeInd : logMul primeInd = primeLog := by
  funext n
  simp only [logMul, primeInd, primeLog]
  split <;> simp

theorem hasDerivAt_primeSeries {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (LSeries primeInd) (-LSeries primeLog s) s := by
  have h : abscissaOfAbsConv primeInd < s.re :=
    abscissa_primeInd.trans_lt (by exact_mod_cast hs)
  simpa only [logMul_primeInd] using LSeries_hasDerivAt h

theorem vonMangoldt_split (n : ℕ) : (Λ n : ℂ) = primeLog n + nonPrimeLog n := by
  unfold primeLog nonPrimeLog
  by_cases hn : n.Prime
  · simp [hn, vonMangoldt_apply_prime hn]
  · simp [hn]

theorem primeLog_norm_le (n : ℕ) : ‖primeLog n‖ ≤ ‖(Λ n : ℂ)‖ := by
  unfold primeLog
  by_cases hn : n.Prime
  · simp [hn, vonMangoldt_apply_prime hn]
  · simp [hn]

theorem summable_nonPrimeLog_term_one : Summable fun n => ‖term nonPrimeLog 1 n‖ := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) 0
  refine h.congr fun n => ?_
  have hr : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n = Λ n := by
    simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]
  rw [hr, norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, one_re, Real.rpow_one]
    unfold nonPrimeLog
    by_cases hp : n.Prime
    · simp [hp]
    · simp [hp, abs_of_nonneg vonMangoldt_nonneg]

def nonPrimeConst : ℝ := ∑' n, ‖term nonPrimeLog 1 n‖

theorem lseries_nonPrimeLog_bound {s : ℂ} (hs : 1 ≤ s.re) :
    LSeriesSummable nonPrimeLog s ∧ ‖LSeries nonPrimeLog s‖ ≤ nonPrimeConst := by
  have hle : ∀ n, ‖term nonPrimeLog s n‖ ≤ ‖term nonPrimeLog 1 n‖ := fun n =>
    norm_term_le_of_re_le_re nonPrimeLog (by simpa using hs) n
  have hsum : LSeriesSummable nonPrimeLog s :=
    Summable.of_norm_bounded summable_nonPrimeLog_term_one hle
  exact ⟨hsum, (norm_tsum_le_tsum_norm hsum.norm).trans
    (Summable.tsum_le_tsum hle hsum.norm summable_nonPrimeLog_term_one)⟩

theorem lseries_primeLog_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries primeLog s = -deriv riemannZeta s / riemannZeta s - LSeries nonPrimeLog s := by
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hn := (lseries_nonPrimeLog_bound hs.le).1
  have hp : LSeriesSummable primeLog s :=
    Summable.of_norm_bounded hΛ.norm fun n => norm_term_le s (primeLog_norm_le n)
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  have he : (↗Λ : ℕ → ℂ) = primeLog + nonPrimeLog := funext vonMangoldt_split
  rw [he, LSeries_add hp hn]
  ring

theorem zeta_ne_one_of_im {v : ℝ} (hv : v ≠ 0) (t : ℝ) : (t : ℂ) + v * I ≠ 1 := by
  intro he
  have := congrArg Complex.im he
  simp at this
  exact hv this

theorem zetaLogDeriv_bounded {v : ℝ} (hv : v ≠ 0) :
    ∃ C, ∀ t : ℝ, 1 ≤ t → t ≤ 2 →
      ‖deriv riemannZeta ((t : ℂ) + v * I) / riemannZeta ((t : ℂ) + v * I)‖ ≤ C := by
  set K := (fun t : ℝ => (t : ℂ) + v * I) '' Icc 1 2
  have hK : IsCompact K :=
    isCompact_Icc.image (continuous_ofReal.add continuous_const)
  have hd : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have han : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := hd.analyticOnNhd isOpen_compl_singleton
  have hcont : ContinuousOn (fun s => deriv riemannZeta s / riemannZeta s) K := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : (t : ℂ) + v * I ∈ ({1}ᶜ : Set ℂ) := zeta_ne_one_of_im hv t
    have h0 : riemannZeta ((t : ℂ) + v * I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simpa using ht.1)
    exact ((han.deriv _ h1).continuousAt.div (han _ h1).continuousAt h0).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨C, fun t h1 h2 => hC _ ⟨t, ⟨h1, h2⟩, rfl⟩⟩

theorem primeLogSeries_bounded {v : ℝ} (hv : v ≠ 0) :
    ∃ C, ∀ σ : ℝ, 1 < σ → σ ≤ 2 → ‖LSeries primeLog ((σ : ℂ) + v * I)‖ ≤ C := by
  obtain ⟨C, hC⟩ := zetaLogDeriv_bounded hv
  refine ⟨C + nonPrimeConst, fun σ h1 h2 => ?_⟩
  have hre : 1 < ((σ : ℂ) + v * I).re := by simpa using h1
  rw [lseries_primeLog_eq hre]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (lseries_nonPrimeLog_bound hre.le).2)
  rw [neg_div, norm_neg]
  exact hC σ h1.le h2

theorem primeSeries_bounded {v : ℝ} (hv : v ≠ 0) :
    ∃ C, ∀ σ : ℝ, 1 < σ → σ ≤ 2 → ‖LSeries primeInd ((σ : ℂ) + v * I)‖ ≤ C := by
  obtain ⟨C, hC⟩ := primeLogSeries_bounded hv
  set seg : Set ℂ := ({c : ℂ | 1 < c.re} ∩ {c : ℂ | c.re ≤ 2}) ∩
    ({c : ℂ | c.im ≤ v} ∩ {c : ℂ | v ≤ c.im})
  have hconv : Convex ℝ seg :=
    ((convex_halfSpace_re_gt 1).inter (convex_halfSpace_re_le 2)).inter
      ((convex_halfSpace_im_le v).inter (convex_halfSpace_im_ge v))
  have hmem : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → (σ : ℂ) + v * I ∈ seg := fun σ h1 h2 => by
    simp [seg, h1, h2]
  have hdiff : ∀ x ∈ seg, DifferentiableAt ℂ (LSeries primeInd) x := fun x hx =>
    (hasDerivAt_primeSeries hx.1.1).differentiableAt
  have hbound : ∀ x ∈ seg, ‖deriv (LSeries primeInd) x‖ ≤ C := by
    intro x hx
    have hx' : x = ((x.re : ℝ) : ℂ) + v * I := by
      apply Complex.ext <;> simp [le_antisymm (show x.im ≤ v from hx.2.1) (show v ≤ x.im from hx.2.2)]
    rw [(hasDerivAt_primeSeries hx.1.1).deriv, norm_neg, hx']
    exact hC x.re hx.1.1 hx.1.2
  set x₀ : ℂ := ((2 : ℝ) : ℂ) + v * I
  refine ⟨‖LSeries primeInd x₀‖ + C, fun σ h1 h2 => ?_⟩
  have hmv := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hbound
    (hmem 2 one_lt_two le_rfl) (hmem σ h1 h2)
  have hd : ‖((σ : ℂ) + v * I) - x₀‖ ≤ 1 := by
    have he : ((σ : ℂ) + v * I) - x₀ = ((σ - 2 : ℝ) : ℂ) := by
      simp only [x₀]
      push_cast
      ring
    rw [he, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC σ h1 h2)
  have := norm_sub_norm_le (LSeries primeInd ((σ : ℂ) + v * I)) (LSeries primeInd x₀)
  nlinarith [mul_le_mul_of_nonneg_left hd hC0]

theorem primeSeries_re_eq {σ : ℝ} (hσ : 1 < σ) :
    (LSeries primeInd σ).re = ∑' n : ℕ, if n.Prime then (n : ℝ) ^ (-σ) else 0 := by
  have hs : LSeriesSummable primeInd σ :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_primeInd.trans_lt (by exact_mod_cast hσ))
  rw [LSeries, Complex.re_tsum hs]
  congr 1
  funext n
  rw [term_def]
  by_cases hp : n.Prime
  · have hn : n ≠ 0 := hp.ne_zero
    rw [ite_eq_right hn, ite_eq_left hp, primeInd, ite_eq_left hp, ← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg n),
      ← ofReal_one, ← ofReal_div, ofReal_re, Real.rpow_neg (Nat.cast_nonneg n), one_div]
  · rw [ite_eq_right hp, primeInd, ite_eq_right hp]
    split <;> simp

theorem primeSeries_re_tendsto :
    Tendsto (fun σ : ℝ => (LSeries primeInd σ).re) (𝓝[>] 1) atTop := by
  rw [tendsto_atTop]
  intro M
  set r1 : ℕ → ℝ := fun n => if n.Prime then (n : ℝ) ^ (-(1 : ℝ)) else 0
  have hns : ¬ Summable r1 := by
    intro hs
    have hc := hs.comp_injective (i := fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective
    apply Nat.Primes.not_summable_one_div
    refine hc.congr fun p => ?_
    simp [r1, p.prop, Real.rpow_neg_one]
  have hF : ∃ F : Finset ℕ, M + 1 < ∑ n ∈ F, r1 n := by
    by_contra hcon
    push Not at hcon
    exact hns (summable_of_sum_le (fun n => by simp only [r1]; split <;> positivity) hcon)
  obtain ⟨F, hFM⟩ := hF
  set g : ℝ → ℕ → ℝ := fun σ n => if n.Prime then (n : ℝ) ^ (-σ) else 0
  have hcont : Tendsto (fun σ : ℝ => ∑ n ∈ F, g σ n) (𝓝 1) (𝓝 (∑ n ∈ F, g 1 n)) := by
    apply tendsto_finsetSum
    intro n _
    by_cases hn : n.Prime
    · simp only [g, ite_eq_left hn]
      exact ((Real.continuousAt_const_rpow (by exact_mod_cast hn.ne_zero)).comp
        continuousAt_neg).tendsto
    · simp only [g, ite_eq_right hn]
      exact tendsto_const_nhds
  have hev : ∀ᶠ σ in 𝓝 (1 : ℝ), M < ∑ n ∈ F, g σ n :=
    hcont.eventually (lt_mem_nhds (by simp only [g]; linarith))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with σ hσ hσ1
  have hσ1' : 1 < σ := hσ1
  rw [primeSeries_re_eq hσ1']
  have hr0 : ∀ n, 0 ≤ g σ n := fun n => by
    simp only [g]
    split <;> positivity
  have hrs : Summable (g σ) := by
    refine (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).of_nonneg_of_le hr0 fun n => ?_
    simp only [g]
    split
    · exact le_rfl
    · positivity
  have := hrs.sum_le_tsum F (fun n _ => hr0 n)
  simp only [g] at this hσ
  linarith

end Selberg.Boundary
