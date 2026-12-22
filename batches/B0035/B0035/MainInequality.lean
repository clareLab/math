module

public import B0035.DiagonalGain
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Finset

namespace B0035
open Statements

variable {n a L : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem eta_sq_le (b : ℕ) (hb : 1 ≤ b) (p : ℝ) (k : ℤ) (hk : (b : ℝ) * p = k) :
    eta b ^ 2 ≤ (2 * p - 1) ^ 2 := by
  unfold eta
  split_ifs with hodd
  · obtain ⟨c, hc⟩ := hodd
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
    have e : (b : ℝ) * (2 * p - 1) = ((2 * k - b : ℤ) : ℝ) := by push_cast; linarith
    have hne : (2 * k - b : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℤ) ≤ (2 * k - b) ^ 2 := (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hne)
    have h1' : (1 : ℝ) ≤ ((b : ℝ) * (2 * p - 1)) ^ 2 := by rw [e]; exact_mod_cast h1
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    nlinarith [h1']
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

theorem prow_mul_int (b : ℕ) (hI : IsBInt n b Q) (i : ZMod n) :
    ∃ k : ℤ, (b : ℝ) * prow n L Q i = k := by
  choose K hK using hI
  refine ⟨∑ u, if 1 ≤ arc n i u then (if |arc n i u| ≤ L then K i u else 0) else 0, ?_⟩
  unfold prow qs
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp [hK]

theorem pcol_mul_int (b : ℕ) (hI : IsBInt n b Q) (u : ZMod n) :
    ∃ k : ℤ, (b : ℝ) * pcol n L Q u = k := by
  choose K hK using hI
  refine ⟨∑ i, if 1 ≤ arc n i u then (if |arc n i u| ≤ L then K i u else 0) else 0, ?_⟩
  unfold pcol qs
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [hK]

theorem gDiag_le (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hL1 : 1 ≤ L)
    (hL : 2 * L + 1 ≤ a) : gDiag n a Q ≤ 8 * L + wl n L Q := by
  refine le_trans ?_ (diag_le P hQ hL1 hL)
  unfold gDiag
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => ?_
  have h0 := nonneg_of_mem_doublyStochastic hQ (i := i) (j := u)
  have h1 := le_one_of_mem_doublyStochastic hQ (i := i) (j := u)
  have h2 := abs_nonneg ((fV n a (2 * i + 1) : ℝ) - fV n a (2 * u))
  nlinarith [mul_nonneg (mul_nonneg h0 h2) (sub_nonneg.mpr h1)]

theorem main_inequality_aux (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hL1 : 1 ≤ L)
    (hL : 2 * L + 1 ≤ a) (η2 : ℝ) (hzr : ∀ i, η2 ≤ (2 * prow n L Q i - 1) ^ 2)
    (hzc : ∀ u, η2 ≤ (2 * pcol n L Q u - 1) ^ 2) :
    (n : ℝ) + a + (n - a) * η2 - wl n L Q * (12 * L + 19 + 3 * wl n L Q) - 24 * L - 8
      ≤ cost n a Q := by
  have hLn : 2 * L ≤ n := by have := P.two_a; omega
  have hdec := cost_decomp P Q
  have hlong := costBar_sub_shortCost_ge (L := L) P hQ hLn
  have hshortRow := shortCost_ge_bandRow P hQ hL1 hL
  have hshortCol := shortCost_ge_bandCol P hQ hL1 hL
  have hbandRow := bandRow_ge (L := L) P hQ
  have hbandCol := bandCol_ge (L := L) P hQ
  have hgrow := gRow_ge (L := L) P hQ hL
  have hgcol := gCol_ge (L := L) P hQ hL
  have hgdd := gDiag_le (L := L) P hQ hL1 hL
  have hsA : ∑ i : ZMod n, (fV n a (2 * i + 1) : ℝ) = a - 1 := by
    have := sum_fV_two_mul_add_one P; exact_mod_cast this
  have hsB : ∑ u : ZMod n, (fV n a (2 * u) : ℝ) = a + 1 := by
    have := sum_fV_two_mul P; exact_mod_cast this
  have hbr : (a - 1 : ℝ) + (n - (a - 1)) * η2
      ≤ ∑ i, (2 * prow n L Q i - 1) ^ 2
        + ∑ i, (fV n a (2 * i + 1) : ℝ) * (1 - (2 * prow n L Q i - 1) ^ 2) := by
    have hpt : ∀ i : ZMod n, (fV n a (2 * i + 1) : ℝ) + (1 - (fV n a (2 * i + 1) : ℝ)) * η2
        ≤ (2 * prow n L Q i - 1) ^ 2
          + (fV n a (2 * i + 1) : ℝ) * (1 - (2 * prow n L Q i - 1) ^ 2) := by
      intro i
      have hf0 : (0 : ℝ) ≤ fV n a (2 * i + 1) := by exact_mod_cast fV_nonneg P _
      have hf1 : (fV n a (2 * i + 1) : ℝ) ≤ 1 := by exact_mod_cast fV_le_one P _
      nlinarith [mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr (hzr i))]
    have hs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (ZMod n))) => hpt i
    have e1 : ∑ i : ZMod n, ((fV n a (2 * i + 1) : ℝ) + (1 - (fV n a (2 * i + 1) : ℝ)) * η2)
        = (a - 1 : ℝ) + (n - (a - 1)) * η2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsA,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [e1, Finset.sum_add_distrib] at hs
    exact hs
  have hbc : (a + 1 : ℝ) + (n - (a + 1)) * η2
      ≤ ∑ u, (2 * pcol n L Q u - 1) ^ 2
        + ∑ u, (fV n a (2 * u) : ℝ) * (1 - (2 * pcol n L Q u - 1) ^ 2) := by
    have hpt : ∀ u : ZMod n, (fV n a (2 * u) : ℝ) + (1 - (fV n a (2 * u) : ℝ)) * η2
        ≤ (2 * pcol n L Q u - 1) ^ 2
          + (fV n a (2 * u) : ℝ) * (1 - (2 * pcol n L Q u - 1) ^ 2) := by
      intro u
      have hf0 : (0 : ℝ) ≤ fV n a (2 * u) := by exact_mod_cast fV_nonneg P _
      have hf1 : (fV n a (2 * u) : ℝ) ≤ 1 := by exact_mod_cast fV_le_one P _
      nlinarith [mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr (hzc u))]
    have hs := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset (ZMod n))) => hpt u
    have e1 : ∑ u : ZMod n, ((fV n a (2 * u) : ℝ) + (1 - (fV n a (2 * u) : ℝ)) * η2)
        = (a + 1 : ℝ) + (n - (a + 1)) * η2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsB,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [e1, Finset.sum_add_distrib] at hs
    exact hs
  nlinarith

theorem main_inequality (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (b : ℕ) (hb : 1 ≤ b)
    (hI : IsBInt n b Q) (hL1 : 1 ≤ L) (hL : 2 * L + 1 ≤ a) :
    (n : ℝ) + a + (n - a) * eta b ^ 2 - wl n L Q * (12 * L + 19 + 3 * wl n L Q) - 24 * L - 8
      ≤ cost n a Q :=
  main_inequality_aux P hQ hL1 hL (eta b ^ 2)
    (fun i => by obtain ⟨k, hk⟩ := prow_mul_int (L := L) b hI i; exact eta_sq_le b hb _ k hk)
    (fun u => by obtain ⟨k, hk⟩ := pcol_mul_int (L := L) b hI u; exact eta_sq_le b hb _ k hk)

theorem main_inequality_infty (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hL1 : 1 ≤ L)
    (hL : 2 * L + 1 ≤ a) :
    (n : ℝ) + a - wl n L Q * (12 * L + 19 + 3 * wl n L Q) - 24 * L - 8 ≤ cost n a Q := by
  have h := main_inequality_aux P hQ hL1 hL 0 (fun i => sq_nonneg _) (fun u => sq_nonneg _)
  linarith

end B0035
