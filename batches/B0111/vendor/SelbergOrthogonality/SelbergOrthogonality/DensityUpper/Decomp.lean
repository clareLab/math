module

public import SelbergOrthogonality.DensityUpper.Blocks

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory Complex ArithmeticFunction
namespace Selberg

def trunc (μ : Coeff) (X : ℝ) : Coeff := ⟨fun n => if (n : ℝ) ≤ X then μ n else 0, by simp⟩

def merr (a μ : Coeff) (X Y : ℝ) : Coeff := cutoff a Y * trunc μ X - 1

def piece (c : Coeff) (X : ℝ) (j : ℕ) : Coeff :=
  ⟨fun n => if X * 2 ^ j < (n : ℝ) ∧ (n : ℝ) ≤ X * 2 ^ (j + 1) then c n else 0, by
    split_ifs <;> simp⟩

theorem coeff_sub_apply (f g : Coeff) (n : ℕ) : (f - g) n = f n - g n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, ← sub_eq_add_neg]

theorem trunc_apply (μ : Coeff) (X : ℝ) (n : ℕ) :
    trunc μ X n = if (n : ℝ) ≤ X then μ n else 0 := rfl

theorem piece_apply (c : Coeff) (X : ℝ) (j n : ℕ) :
    piece c X j n = if X * 2 ^ j < (n : ℝ) ∧ (n : ℝ) ≤ X * 2 ^ (j + 1) then c n else 0 := rfl

theorem trunc_support (μ : Coeff) (X : ℝ) (n : ℕ) (hn : ⌊X⌋₊ + 1 ≤ n) :
    trunc μ X n = 0 := by
  rw [trunc_apply, ite_eq_right]
  intro h
  have := Nat.le_floor h
  omega

theorem norm_cutoff_le (a : Coeff) (Y : ℝ) (n : ℕ) : ‖cutoff a Y n‖ ≤ ‖absC a n‖ := by
  rw [cutoff_apply, norm_absC, norm_mul, V0c, Complex.norm_real,
    Real.norm_of_nonneg (V0_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (V0_le_one _)

theorem norm_trunc_le (μ : Coeff) (X : ℝ) (n : ℕ) : ‖trunc μ X n‖ ≤ ‖absC μ n‖ := by
  rw [trunc_apply, norm_absC]
  split_ifs
  · exact le_rfl
  · simp

theorem merr_small {a μ : Coeff} (hμ : a * μ = 1) {X Y : ℝ} (hXY : X ≤ Y) (hY : 0 < Y) (n : ℕ)
    (hn : (n : ℝ) ≤ X) : merr a μ X Y n = 0 := by
  rw [merr, coeff_sub_apply]
  have e : (cutoff a Y * trunc μ X) n = (a * μ) n := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have hn0 : n ≠ 0 := hx'.2
    have h1 : x.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨x.2, hx'.1.symm⟩
    have h2 : x.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨x.1, by rw [← hx'.1, mul_comm]⟩
    have h1' : (x.1 : ℝ) ≤ X := (Nat.cast_le.mpr h1).trans hn
    have h2' : (x.2 : ℝ) ≤ X := (Nat.cast_le.mpr h2).trans hn
    rw [cutoff_apply, trunc_apply, ite_eq_left h2', V0c, V0_one]
    · simp
    · rw [abs_of_nonneg (by positivity), div_le_one hY]
      linarith
  rw [e, hμ, sub_self]

theorem merr_one {a μ : Coeff} (hμ : a * μ = 1) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) :
    merr a μ X Y 1 = 0 :=
  merr_small hμ hXY (by linarith) 1 (by simpa using hX)

theorem merr_large (a μ : Coeff) {X Y : ℝ} (hX : 1 ≤ X) (hY : 0 < Y) (n : ℕ)
    (hn : (⌊2 * Y⌋₊ + 1) * (⌊X⌋₊ + 1) ≤ n) : merr a μ X Y n = 0 := by
  have hX1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have h2 : 2 ≤ (⌊2 * Y⌋₊ + 1) * (⌊X⌋₊ + 1) := by nlinarith
  have hn1 : n ≠ 1 := by omega
  rw [merr, coeff_sub_apply, ArithmeticFunction.one_apply_ne hn1, sub_zero]
  exact mul_support_bound (cutoff_support hY) (trunc_support μ X) n hn

theorem merr_norm_le {a μ : Coeff} (hμ : a * μ = 1) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) (n : ℕ) :
    ‖merr a μ X Y n‖ ≤ ‖(absC a * absC μ) n‖ := by
  by_cases hn : n = 1
  · subst hn
    rw [merr_one hμ hX hXY, norm_zero]
    exact norm_nonneg _
  rw [merr, coeff_sub_apply, ArithmeticFunction.one_apply_ne hn, sub_zero]
  exact maj_mul (NR_absC a) (NR_absC μ) (norm_cutoff_le a Y) (norm_trunc_le μ X) n

theorem piece_ne_zero {c : Coeff} {X : ℝ} {j n : ℕ} (h : piece c X j n ≠ 0) :
    (X * 2 ^ j < (n : ℝ) ∧ (n : ℝ) ≤ X * 2 ^ (j + 1)) ∧ c n ≠ 0 := by
  rw [piece_apply] at h
  split_ifs at h with hc
  · exact ⟨hc, h⟩
  · exact absurd rfl h

theorem piece_norm_le (c : Coeff) (X : ℝ) (j n : ℕ) : ‖piece c X j n‖ ≤ ‖c n‖ := by
  rw [piece_apply]
  split_ifs
  · exact le_rfl
  · simp

theorem piece_sum {c : Coeff} {X : ℝ} (hX : 0 ≤ X) {J : ℕ} (hsmall : ∀ n : ℕ, (n : ℝ) ≤ X → c n = 0)
    (hlarge : ∀ n : ℕ, X * 2 ^ J < (n : ℝ) → c n = 0) (n : ℕ) :
    ∑ j ∈ Finset.range J, piece c X j n = c n := by
  set G : ℕ → ℂ := fun j => if (n : ℝ) ≤ X * 2 ^ j then c n else 0 with hG
  have hpiece : ∀ j, piece c X j n = G (j + 1) - G j := by
    intro j
    rw [piece_apply, hG]
    simp only
    have hmono : X * 2 ^ j ≤ X * 2 ^ (j + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hX
    by_cases h1 : (n : ℝ) ≤ X * 2 ^ j
    · rw [ite_eq_left (h1.trans hmono), ite_eq_left h1, sub_self, ite_eq_right]
      intro h; linarith [h.1]
    · by_cases h2 : (n : ℝ) ≤ X * 2 ^ (j + 1)
      · rw [ite_eq_left ⟨not_le.mp h1, h2⟩, ite_eq_left h2, ite_eq_right h1, sub_zero]
      · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2, ite_eq_right h1, sub_zero]
  rw [Finset.sum_congr rfl fun j _ => hpiece j, Finset.sum_range_sub G J, hG]
  simp only [pow_zero, mul_one]
  have h0 : (if (n : ℝ) ≤ X then c n else 0) = 0 := by
    split_ifs with h
    · exact hsmall n h
    · rfl
  rw [h0, sub_zero]
  by_cases h : (n : ℝ) ≤ X * 2 ^ J
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, hlarge n (not_le.mp h)]

theorem lseries_merr (a μ : Coeff) (X : ℝ) {Y : ℝ} (hY : 0 < Y) (s : ℂ) :
    LSeries ⇑(merr a μ X Y) s = LSeries ⇑(cutoff a Y) s * LSeries ⇑(trunc μ X) s - 1 := by
  have e : ⇑(merr a μ X Y) = ⇑(cutoff a Y * trunc μ X) - ⇑(1 : Coeff) :=
    funext fun n => coeff_sub_apply _ _ n
  have hs1 := mul_support_bound (cutoff_support (a := a) hY) (trunc_support μ X)
  rw [e, LSeries_sub (lseriesSummable_of_support hs1 s)
    (lseriesSummable_of_support (N := 2) (fun n hn => ArithmeticFunction.one_apply_ne
      (show n ≠ 1 by omega)) s),
    lseries_mul_of_support (cutoff_support hY) (trunc_support μ X), lseries_one]

theorem lseries_piece_sum {c : Coeff} {X : ℝ} (hX : 0 ≤ X) {J : ℕ}
    (hsmall : ∀ n : ℕ, (n : ℝ) ≤ X → c n = 0)
    (hlarge : ∀ n : ℕ, X * 2 ^ J < (n : ℝ) → c n = 0) (s : ℂ) :
    LSeries ⇑c s = ∑ j ∈ Finset.range J, LSeries ⇑(piece c X j) s := by
  set N₀ := ⌊X * 2 ^ J⌋₊ + 1
  have hbig : ∀ n, N₀ ≤ n → X * 2 ^ J < (n : ℝ) := by
    intro n hn
    have := Nat.lt_floor_add_one (X * 2 ^ J)
    have h3 : ((⌊X * 2 ^ J⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast at h3
    linarith
  have hc : ∀ n, N₀ ≤ n → c n = 0 := fun n hn => hlarge n (hbig n hn)
  have hp : ∀ j n, N₀ ≤ n → piece c X j n = 0 := by
    intro j n hn
    by_contra h
    exact (piece_ne_zero h).2 (hc n hn)
  rw [lseries_eq_sum hc]
  rw [Finset.sum_congr rfl fun j _ => lseries_eq_sum (hp j) s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn.ne']
  rw [← Finset.sum_div, piece_sum hX hsmall hlarge]

theorem MeanSquare.linear_bound {f : Coeff} (hf : MeanSquare f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖f n‖ ≤ C * n := by
  have hs := hf 1 one_pos
  set S := ∑' n : ℕ, ‖f n‖ ^ 2 / (n : ℝ) ^ ((1 : ℝ) + 1)
  have hS : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨Real.sqrt S, Real.sqrt_nonneg _, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ‖f n‖ ^ 2 / (n : ℝ) ^ ((1 : ℝ) + 1) ≤ S :=
    hs.le_tsum n (fun m _ => by positivity)
  have e : (n : ℝ) ^ ((1 : ℝ) + 1) = (n : ℝ) ^ 2 := by
    rw [show ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e, div_le_iff₀ (by positivity)] at h1
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (two_ne_zero), mul_pow,
    Real.sq_sqrt hS]
  exact h1

theorem trunc_lseries_le {μ : Coeff} {Cμ X : ℝ} (hC : 0 ≤ Cμ) (hX : 0 ≤ X)
    (hμ : ∀ n : ℕ, ‖μ n‖ ≤ Cμ * n) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖LSeries ⇑(trunc μ X) z‖ ≤ Cμ * (X + 1) ^ 2 := by
  rw [lseries_eq_sum (trunc_support μ X)]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.range (⌊X⌋₊ + 1), ‖LSeries.term (⇑(trunc μ X)) z n‖ ≤ Cμ * X := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp; positivity
    rw [LSeries.term_of_ne_zero hn0.ne', norm_div, Complex.norm_natCast_cpow_of_pos hn0]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ z.re := Real.one_le_rpow (by exact_mod_cast hn0) hz
    rw [div_le_iff₀ (by linarith)]
    rw [Finset.mem_range] at hn
    have hnX : (n : ℝ) ≤ X := by
      have : n ≤ ⌊X⌋₊ := by omega
      exact (Nat.le_floor_iff hX).mp this
    calc ‖trunc μ X n‖ ≤ ‖absC μ n‖ := norm_trunc_le μ X n
      _ = ‖μ n‖ := norm_absC μ n
      _ ≤ Cμ * n := hμ n
      _ ≤ Cμ * X := mul_le_mul_of_nonneg_left hnX hC
      _ ≤ Cμ * X * (n : ℝ) ^ z.re := le_mul_of_one_le_right (by positivity) h1
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
  push_cast
  nlinarith [mul_nonneg hC hX]

end Selberg
