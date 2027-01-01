module

public import B0198.Arithmetic.SupportLog
public import B0198.Arithmetic.NegativeReciprocals

@[expose] public section

namespace B0198.Arithmetic

open Finset NumberField Filter
open scoped Classical

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

noncomputable def allowedPrimes (χ : RayCharacter K) (b X : ℝ) : Finset (PrimeIdeal F) :=
  (primesUpTo F X).filter fun p => Real.exp (b ^ 8) < primeNorm p ∧ ¬ detects χ p

theorem log_allowedProduct_le (χ : RayCharacter K) {X Y b : ℝ} (hy : 0 ≤ Y) (hx : Y ≤ X) :
    Real.log (primeProduct (allowedPrimes (F := F) χ b X)) +
      (reciprocalSum (detects (F := F) χ) Y -
        reciprocalSum (detects (F := F) χ) (Real.exp (b ^ 8))) ≤
          reciprocalSum (fun _ : PrimeIdeal F => True) X := by
  let P := detects (F := F) χ
  have hh : reciprocalSum P Y ≤ reciprocalSum P X := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ?_)
      (fun p _ _ => (inv_pos.mpr (primeNorm_pos p)).le)
    intro p hp
    exact (mem_primesUpTo (hy.trans hx) p).mpr (((mem_primesUpTo hy p).mp hp).trans hx)
  have he : (∑ p ∈ allowedPrimes (F := F) χ b X, (primeNorm p)⁻¹) +
      reciprocalSum P X ≤ reciprocalSum (fun _ : PrimeIdeal F => True) X := by
    simp only [allowedPrimes, reciprocalSum, filter_true, sum_filter, ← sum_add_distrib, P]
    refine sum_le_sum fun p _ => ?_
    have hp := (inv_pos.mpr (primeNorm_pos p)).le
    split_ifs <;> simp_all only [not_true_eq_false, and_false, add_zero, zero_add] <;> tauto
  exact le_trans (add_le_add (log_primeProduct_bounds _).1
    ((sub_le_self _ (reciprocalSum_nonneg _ _)).trans hh)) he

theorem allowedProduct_bound (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [FiniteDimensional F K] [IsGalois F K] {D : ℝ} (hd : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, let b := Real.log (Real.log X)
      ∀ χ : RayCharacter K, χ.Nonprincipal → χ.Quadratic →
        Real.log (idealNorm χ.modulus) ≤ D * b ^ 9 →
          primeProduct (allowedPrimes (F := F) χ b X) ≤
            B * Real.log X * Real.exp (-(8 * Module.finrank F K : ℝ)⁻¹ * b) := by
  obtain ⟨C, _, hc⟩ := mertens F
  refine ⟨Real.exp C, Real.exp_pos _, ?_⟩
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually (jointReciprocals F K D hd), ht.eventually
    (eventually_ge_atTop 0), eventually_ge_atTop 3] with X hj hb hx
  intro b χ hn hq hm
  have h1 := (hj χ hn hq hm).1
  have hl := Real.log_pos (show 1 < X by linarith)
  have hy : Real.exp (Real.exp (b / 2)) ≤ X := by
    have hb' : 0 ≤ b := hb
    rw [← Real.le_log_iff_exp_le (show 0 < X by linarith), ← Real.le_log_iff_exp_le hl]
    exact half_le_self hb'
  have h2 := log_allowedProduct_le (F := F) (b := b) χ (Real.exp_pos _).le hy
  have h3 := (abs_le.mp (hc X hx)).2
  rw [← Real.log_le_log_iff (primeProduct_pos _) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hl.ne',
    Real.log_exp, Real.log_exp, neg_mul, inv_mul_eq_div]
  simp only [Function.comp_apply] at h1
  unfold b at *
  linarith

end B0198.Arithmetic
