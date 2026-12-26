module

public import B0139.Entropy.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace B0139

open Finset Real

section Pointwise

theorem sq_sub_div_four_le {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hqM : M = 0 → q = 0) : (q - M) ^ 2 / 4 ≤ q * log q - q * log M - q + M := by
  rcases hq0.eq_or_lt with hq | hq
  · rw [← hq]
    nlinarith
  rcases hM0.eq_or_lt with hM | hM
  · exact absurd (hqM hM.symm) hq.ne'
  obtain ⟨a, ha, hqa⟩ : ∃ a : ℝ, 0 < a ∧ q = a ^ 2 :=
    ⟨sqrt q, sqrt_pos.2 hq, (sq_sqrt hq.le).symm⟩
  obtain ⟨b, hb, hMb⟩ : ∃ b : ℝ, 0 < b ∧ M = b ^ 2 :=
    ⟨sqrt M, sqrt_pos.2 hM, (sq_sqrt hM.le).symm⟩
  have hlog : log b - log a ≤ b / a - 1 := by
    rw [← log_div hb.ne' ha.ne']
    exact log_le_sub_one_of_pos (div_pos hb ha)
  have key : a ^ 2 - a * b ≤ a ^ 2 * (log a - log b) := by
    have e : a ^ 2 * (b / a - 1) = a * b - a ^ 2 := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg a)]
  have hab : (a + b) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a - b)]
  have h4 : (a ^ 2 - b ^ 2) ^ 2 ≤ 4 * (a - b) ^ 2 := by
    have e : (a ^ 2 - b ^ 2) ^ 2 = (a - b) ^ 2 * (a + b) ^ 2 := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hab (sq_nonneg (a - b))]
  rw [hqa, hMb, log_pow, log_pow]
  push_cast
  nlinarith

theorem negMulLog_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) : negMulLog x ≤ 1 - x := by
  rcases hx0.eq_or_lt with h | h
  · rw [← h]
    simp
  have := log_le_sub_one_of_pos (inv_pos.2 h)
  rw [log_inv] at this
  have e : x * (x⁻¹ - 1) = 1 - x := by
    field_simp
  unfold negMulLog
  nlinarith [mul_le_mul_of_nonneg_left this h.le]

theorem negMulLog_le_two_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    negMulLog x ≤ 2 * sqrt x := by
  have hy0 : 0 ≤ sqrt x := sqrt_nonneg x
  have hy1 : sqrt x ≤ 1 := by
    have := sqrt_le_sqrt hx1
    rwa [sqrt_one] at this
  have hxy : x = sqrt x ^ 2 := (sq_sqrt hx0).symm
  have h := negMulLog_le_one_sub hy0
  have e : negMulLog x = 2 * sqrt x * negMulLog (sqrt x) := by
    unfold negMulLog
    conv_lhs => rw [hxy]
    rw [log_pow]
    push_cast
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * sqrt x)]

end Pointwise

section Laws

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def lawEntropy (m : G → ℝ) : ℝ := ∑ a, negMulLog (m a)

def sqDist (m m' : G → ℝ) : ℝ := ∑ a, (m a - m' a) ^ 2

def shiftLaw (m : G → ℝ) (t : G) : G → ℝ := fun z => m (z - t)

def convLaw (m w : G → ℝ) : G → ℝ := fun z => ∑ t, w t * m (z - t)

omit [DecidableEq G] in
theorem lawEntropy_shift (m : G → ℝ) (t : G) : lawEntropy (shiftLaw m t) = lawEntropy m :=
  Equiv.sum_comp (Equiv.subRight t) fun z => negMulLog (m z)

omit [DecidableEq G] in
theorem sum_shiftLaw (m : G → ℝ) (t : G) : ∑ z, shiftLaw m t z = ∑ z, m z :=
  Equiv.sum_comp (Equiv.subRight t) m

omit [DecidableEq G] [AddCommGroup G] in
theorem le_one_of_isLaw {m : G → ℝ} (hm : IsLaw m) (a : G) : m a ≤ 1 := by
  rw [← hm.2]
  exact single_le_sum (fun b _ => hm.1 b) (mem_univ a)

omit [DecidableEq G] in
theorem convLaw_nonneg {m w : G → ℝ} (hm : IsLaw m) (hw : IsLaw w) (z : G) :
    0 ≤ convLaw m w z :=
  sum_nonneg fun t _ => mul_nonneg (hw.1 t) (hm.1 _)

omit [DecidableEq G] in
theorem convLaw_le_one {m w : G → ℝ} (hm : IsLaw m) (hw : IsLaw w) (z : G) :
    convLaw m w z ≤ 1 := by
  calc convLaw m w z ≤ ∑ t, w t * 1 :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (le_one_of_isLaw hm _) (hw.1 t)
    _ = 1 := by simp [hw.2]

omit [DecidableEq G] in
theorem isLaw_convLaw {m w : G → ℝ} (hm : IsLaw m) (hw : IsLaw w) : IsLaw (convLaw m w) := by
  refine ⟨convLaw_nonneg hm hw, ?_⟩
  unfold convLaw
  rw [sum_comm]
  simp_rw [← mul_sum]
  have h : ∀ t, ∑ z, m (z - t) = 1 := fun t => (sum_shiftLaw m t).trans hm.2
  simp [h, hw.2]

omit [DecidableEq G] in
theorem sum_sqDist_le {m w : G → ℝ} (hm : IsLaw m) (hw : IsLaw w) :
    (∑ t, w t * sqDist (shiftLaw m t) (convLaw m w)) / 4 ≤
      lawEntropy (convLaw m w) - lawEntropy m := by
  set M := convLaw m w
  have hpt : ∀ t z, w t * (shiftLaw m t z - M z) ^ 2 / 4 ≤
      w t * (shiftLaw m t z * log (shiftLaw m t z) - shiftLaw m t z * log (M z) -
        shiftLaw m t z + M z) := by
    intro t z
    rcases (hw.1 t).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (sq_sub_div_four_le (hm.1 _) (le_one_of_isLaw hm _)
      (convLaw_nonneg hm hw z) (convLaw_le_one hm hw z) fun hM => ?_) (hw.1 t)
    have hle : w t * m (z - t) ≤ M z :=
      single_le_sum (f := fun t => w t * m (z - t)) (fun t _ => mul_nonneg (hw.1 t) (hm.1 _))
        (mem_univ t)
    rw [hM] at hle
    have := hm.1 (z - t)
    show m (z - t) = 0
    nlinarith
  have hsum := sum_le_sum fun t (_ : t ∈ univ) => sum_le_sum fun z (_ : z ∈ univ) => hpt t z
  have hL : ∑ t, ∑ z, w t * (shiftLaw m t z - M z) ^ 2 / 4 =
      (∑ t, w t * sqDist (shiftLaw m t) M) / 4 := by
    rw [sum_div]
    refine sum_congr rfl fun t _ => ?_
    rw [sqDist, mul_sum, sum_div]
  have hR : ∑ t, ∑ z, w t * (shiftLaw m t z * log (shiftLaw m t z) -
      shiftLaw m t z * log (M z) - shiftLaw m t z + M z) = lawEntropy M - lawEntropy m := by
    have e1 : ∀ t, ∑ z, shiftLaw m t z * log (shiftLaw m t z) = -lawEntropy m := by
      intro t
      rw [← lawEntropy_shift m t, lawEntropy, ← sum_neg_distrib]
      exact sum_congr rfl fun z _ => by unfold negMulLog; ring
    have e2 : ∑ t, ∑ z, w t * (shiftLaw m t z * log (M z)) = -lawEntropy M := by
      rw [sum_comm, lawEntropy, ← sum_neg_distrib]
      refine sum_congr rfl fun z _ => ?_
      have : ∑ t, w t * (shiftLaw m t z * log (M z)) = M z * log (M z) := by
        rw [show M z = ∑ t, w t * shiftLaw m t z from rfl, sum_mul]
        exact sum_congr rfl fun t _ => by ring
      rw [this]
      unfold negMulLog
      ring
    have e3 : ∀ t, ∑ z, shiftLaw m t z = 1 := fun t => (sum_shiftLaw m t).trans hm.2
    have e4 : ∑ z, M z = 1 := (isLaw_convLaw hm hw).2
    have e5 : ∑ t, ∑ z, w t * (shiftLaw m t z * log (shiftLaw m t z) -
        shiftLaw m t z * log (M z) - shiftLaw m t z + M z) =
        ∑ t, w t * (∑ z, shiftLaw m t z * log (shiftLaw m t z)) -
          ∑ t, ∑ z, w t * (shiftLaw m t z * log (M z)) -
          ∑ t, w t * (∑ z, shiftLaw m t z) + ∑ t, w t * ∑ z, M z := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
      ring
    rw [e5, e2]
    simp only [e1, e3, e4, mul_one]
    rw [← sum_mul, hw.2]
    ring
  rw [hL, hR] at hsum
  exact hsum

omit [DecidableEq G] in
theorem sum_sqDist_pair_le {m w : G → ℝ} (hw : IsLaw w) (M : G → ℝ) :
    ∑ t, ∑ t', w t * w t' * sqDist (shiftLaw m t) (shiftLaw m t') ≤
      4 * ∑ t, w t * sqDist (shiftLaw m t) M := by
  have hpt : ∀ t t', w t * w t' * sqDist (shiftLaw m t) (shiftLaw m t') ≤
      w t * w t' * (2 * sqDist (shiftLaw m t) M + 2 * sqDist (shiftLaw m t') M) := by
    intro t t'
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw.1 t) (hw.1 t'))
    unfold sqDist
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun z _ => by
      nlinarith [sq_nonneg (shiftLaw m t z + shiftLaw m t' z - 2 * M z)]
  refine (sum_le_sum fun t _ => sum_le_sum fun t' _ => hpt t t').trans_eq ?_
  have e : ∀ t t', w t * w t' * (2 * sqDist (shiftLaw m t) M + 2 * sqDist (shiftLaw m t') M) =
      2 * (w t' * (w t * sqDist (shiftLaw m t) M)) +
        2 * (w t * (w t' * sqDist (shiftLaw m t') M)) :=
    fun t t' => by ring
  simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul, hw.2]
  ring

omit [DecidableEq G] in
theorem sqDist_shiftLaw_shiftLaw (m : G → ℝ) (t t' : G) :
    sqDist (shiftLaw m t) (shiftLaw m t') = sqDist m (shiftLaw m (t' - t)) := by
  unfold sqDist shiftLaw
  refine (Equiv.sum_comp (Equiv.addRight t) _).symm.trans (sum_congr rfl fun z _ => ?_)
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  congr 3
  abel

omit [DecidableEq G] in
theorem sqDist_shiftLaw_nsmul (m : G → ℝ) (s : G) (n : ℕ) :
    sqDist m (shiftLaw m (n • s)) ≤ n ^ 2 * sqDist m (shiftLaw m s) := by
  unfold sqDist shiftLaw
  have htel : ∀ z, m z - m (z - n • s) = ∑ i ∈ range n, (m (z - i • s) - m (z - i • s - s)) := by
    intro z
    have := sum_range_sub' (fun i => m (z - i • s)) n
    simp only [zero_smul, sub_zero] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [succ_nsmul, sub_add_eq_sub_sub]
  have hcs : ∀ z, (∑ i ∈ range n, (m (z - i • s) - m (z - i • s - s))) ^ 2 ≤
      n * ∑ i ∈ range n, (m (z - i • s) - m (z - i • s - s)) ^ 2 := by
    intro z
    have := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ))
      fun i => m (z - i • s) - m (z - i • s - s)
    simpa using this
  have hshift : ∀ i : ℕ, ∑ z, (m (z - i • s) - m (z - i • s - s)) ^ 2 =
      ∑ z, (m z - m (z - s)) ^ 2 := fun i =>
    Equiv.sum_comp (Equiv.subRight (i • s)) fun z => (m z - m (z - s)) ^ 2
  calc ∑ z, (m z - m (z - n • s)) ^ 2
      ≤ ∑ z, n * ∑ i ∈ range n, (m (z - i • s) - m (z - i • s - s)) ^ 2 :=
        sum_le_sum fun z _ => by rw [htel]; exact hcs z
    _ = n * ∑ i ∈ range n, ∑ z, (m (z - i • s) - m (z - i • s - s)) ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ = n ^ 2 * ∑ z, (m z - m (z - s)) ^ 2 := by
        simp only [hshift, sum_const, card_range, nsmul_eq_mul]
        ring

omit [DecidableEq G] in
theorem sqDist_uniform_le {m : G → ℝ} (hm : IsLaw m) (C : ℝ)
    (hC : ∀ r, sqDist m (shiftLaw m r) ≤ C) :
    sqDist m (fun _ => 1 / Fintype.card G) ≤ C := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsum : ∀ z, ∑ r, m (z - r) = 1 := fun z =>
    (Equiv.sum_comp (Equiv.subLeft z) m).trans hm.2
  have hpt : ∀ z, (m z - 1 / Fintype.card G) ^ 2 ≤
      (∑ r, (m z - m (z - r)) ^ 2) / Fintype.card G := by
    intro z
    have e : m z - 1 / Fintype.card G = (∑ r, (m z - m (z - r))) / Fintype.card G := by
      rw [sum_sub_distrib, hsum, sum_const, card_univ, nsmul_eq_mul]
      field_simp
    rw [e, div_pow, le_div_iff₀ hn]
    have := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) fun r => m z - m (z - r)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc sqDist m (fun _ => 1 / Fintype.card G)
      ≤ ∑ z, (∑ r, (m z - m (z - r)) ^ 2) / Fintype.card G := sum_le_sum fun z _ => hpt z
    _ = (∑ r, sqDist m (shiftLaw m r)) / Fintype.card G := by
        rw [← sum_div, sum_comm]
        rfl
    _ ≤ (∑ _r : G, C) / Fintype.card G :=
        div_le_div_of_nonneg_right (sum_le_sum fun r _ => hC r) hn.le
    _ = C := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        field_simp

omit [DecidableEq G] in
theorem log_card_sub_lawEntropy_le {m : G → ℝ} (hm : IsLaw m) :
    log (Fintype.card G) - lawEntropy m ≤
      Fintype.card G * sqDist m (fun _ => 1 / Fintype.card G) := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ a, m a * log (Fintype.card G) + m a * log (m a) ≤
      m a * (Fintype.card G * m a - 1) := by
    intro a
    rcases (hm.1 a).eq_or_lt with h | h
    · rw [← h]
      simp
    rw [← mul_add, ← log_mul hn.ne' h.ne']
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (mul_pos hn h)) h.le
  have h1 : log (Fintype.card G) - lawEntropy m =
      ∑ a, (m a * log (Fintype.card G) + m a * log (m a)) := by
    rw [sum_add_distrib, ← sum_mul, hm.2, one_mul, lawEntropy, sub_eq_add_neg, ←
      sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun a _ => by unfold negMulLog; ring
  have h2 : Fintype.card G * sqDist m (fun _ => 1 / Fintype.card G) =
      ∑ a, m a * (Fintype.card G * m a - 1) := by
    unfold sqDist
    have e : ∀ a, (Fintype.card G : ℝ) * (m a - 1 / Fintype.card G) ^ 2 =
        m a * (Fintype.card G * m a - 1) - m a + 1 / Fintype.card G := fun a => by
      field_simp
      ring
    rw [mul_sum, sum_congr rfl fun a _ => e a, sum_add_distrib, sum_sub_distrib, hm.2, sum_const,
      card_univ, nsmul_eq_mul, mul_one_div_cancel hn.ne']
    ring
  rw [h1, h2]
  exact sum_le_sum fun a _ => hpt a

end Laws

section PrimeField

variable {p : ℕ} [Fact p.Prime]

theorem sqDist_shiftLaw_le_of_ne {m : ZMod p → ℝ} {s : ZMod p} (hs : s ≠ 0) (r : ZMod p) :
    sqDist m (shiftLaw m r) ≤ (p : ℝ) ^ 2 * sqDist m (shiftLaw m s) := by
  obtain ⟨k, hk⟩ := (Equiv.mulRight₀ s hs).surjective r
  have hr : (k.val : ℕ) • s = r := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    simpa using hk
  have h := sqDist_shiftLaw_nsmul m s k.val
  rw [hr] at h
  have hlt : (k.val : ℝ) ≤ p := by exact_mod_cast (ZMod.val_lt k).le
  have h0 : 0 ≤ sqDist m (shiftLaw m s) := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (k.val : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hlt 2
  nlinarith

theorem lawEntropy_convLaw_sub_ge {m w : ZMod p → ℝ} (hm : IsLaw m) (hw : IsLaw w) {Mw : ℝ}
    (hMw : ∀ t, w t ≤ Mw) (hMw1 : Mw ≤ 1) :
    (1 - Mw) * (log p - lawEntropy m) / (16 * (p : ℝ) ^ 3) ≤
      lawEntropy (convLaw m w) - lawEntropy m := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcard : (Fintype.card (ZMod p) : ℝ) = p := by rw [ZMod.card]
  set D := sqDist m (fun _ => 1 / (p : ℝ))
  have hD : ∀ s : ZMod p, s ≠ 0 → D ≤ (p : ℝ) ^ 2 * sqDist m (shiftLaw m s) := by
    intro s hs
    have := sqDist_uniform_le hm _ fun r => sqDist_shiftLaw_le_of_ne hs r
    rwa [hcard] at this
  have hH : log p - lawEntropy m ≤ p * D := by
    have := log_card_sub_lawEntropy_le hm
    rwa [hcard] at this
  have hpair : (1 - Mw) * D / (p : ℝ) ^ 2 ≤
      ∑ t, ∑ t', w t * w t' * sqDist (shiftLaw m t) (shiftLaw m t') := by
    have hterm : ∀ t t', w t * w t' * (if t = t' then 0 else 1) * (D / (p : ℝ) ^ 2) ≤
        w t * w t' * sqDist (shiftLaw m t) (shiftLaw m t') := by
      intro t t'
      have hww := mul_nonneg (hw.1 t) (hw.1 t')
      by_cases htt : t = t'
      · rw [ite_eq_left htt, mul_zero, zero_mul]
        exact mul_nonneg hww (sum_nonneg fun _ _ => sq_nonneg _)
      · rw [ite_eq_right htt, mul_one, sqDist_shiftLaw_shiftLaw]
        refine mul_le_mul_of_nonneg_left ?_ hww
        rw [div_le_iff₀ (by positivity)]
        have := hD (t' - t) (sub_ne_zero.2 (Ne.symm htt))
        linarith
    refine le_trans ?_ (sum_le_sum fun t _ => sum_le_sum fun t' _ => hterm t t')
    have hsq : ∑ t, w t ^ 2 ≤ Mw := by
      calc ∑ t, w t ^ 2 ≤ ∑ t, w t * Mw :=
            sum_le_sum fun t _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hMw t) (hw.1 t)
        _ = Mw := by rw [← sum_mul, hw.2, one_mul]
    have hcount : ∑ t, ∑ t', w t * w t' * (if t = t' then (0 : ℝ) else 1) = 1 - ∑ t, w t ^ 2 := by
      have e : ∀ t, ∑ t', w t * w t' * (if t = t' then (0 : ℝ) else 1) = w t - w t ^ 2 := by
        intro t
        have e1 : ∀ t', w t * w t' * (if t = t' then (0 : ℝ) else 1) =
            w t * w t' - if t = t' then w t * w t' else 0 := fun t' => by
          split_ifs <;> ring
        rw [sum_congr rfl fun t' _ => e1 t', sum_sub_distrib, ← mul_sum, hw.2, sum_ite_eq]
        simp [sq]
      rw [sum_congr rfl fun t _ => e t, sum_sub_distrib, hw.2]
    have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
    calc (1 - Mw) * D / (p : ℝ) ^ 2 ≤ (1 - ∑ t, w t ^ 2) * (D / (p : ℝ) ^ 2) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ∑ t, ∑ t', w t * w t' * (if t = t' then 0 else 1) * (D / (p : ℝ) ^ 2) := by
          rw [← hcount, sum_mul]
          exact sum_congr rfl fun t _ => by rw [sum_mul]
  have h1 := sum_sqDist_le hm hw
  have h2 := sum_sqDist_pair_le (m := m) hw (convLaw m w)
  have hMw0 : 0 ≤ 1 - Mw := by linarith
  have h3 : (1 - Mw) * (log p - lawEntropy m) ≤ (1 - Mw) * (p * D) :=
    mul_le_mul_of_nonneg_left hH hMw0
  rw [div_le_iff₀ (by positivity)]
  have h4 : (1 - Mw) * D ≤ (p : ℝ) ^ 2 * (16 * (lawEntropy (convLaw m w) - lawEntropy m)) := by
    rw [div_le_iff₀ (by positivity)] at hpair
    nlinarith
  nlinarith

theorem lawEntropy_le_sqrt {m : ZMod p → ℝ} (hm : IsLaw m) (a₀ : ZMod p) :
    lawEntropy m ≤ 2 * p * sqrt (1 - m a₀) := by
  have hν0 : 0 ≤ 1 - m a₀ := by linarith [le_one_of_isLaw hm a₀]
  have hν1 : 1 - m a₀ ≤ 1 := by linarith [hm.1 a₀]
  have hsq : 1 - m a₀ ≤ sqrt (1 - m a₀) := by
    have h1 : sqrt (1 - m a₀) ≤ 1 := by
      have := sqrt_le_sqrt hν1
      rwa [sqrt_one] at this
    have h2 := sq_sqrt hν0
    nlinarith [sqrt_nonneg (1 - m a₀)]
  have hother : ∀ a ∈ univ.erase a₀, m a ≤ 1 - m a₀ := by
    intro a ha
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ {a, a₀}) fun b _ _ => hm.1 b
    rw [hm.2, sum_pair (ne_of_mem_erase ha)] at h
    linarith
  have hterm : ∀ a ∈ univ.erase a₀, negMulLog (m a) ≤ 2 * sqrt (1 - m a₀) := fun a ha =>
    (negMulLog_le_two_sqrt (hm.1 a) (le_one_of_isLaw hm a)).trans
      (by nlinarith [sqrt_le_sqrt (hother a ha)])
  have hcard : ((univ.erase a₀).card : ℝ) = p - 1 := by
    rw [card_erase_of_mem (mem_univ a₀), card_univ, ZMod.card]
    have := (Fact.out : p.Prime).one_le
    push_cast [this]
    ring
  unfold lawEntropy
  rw [← add_sum_erase _ _ (mem_univ a₀)]
  have h1 := negMulLog_le_one_sub (hm.1 a₀)
  have h2 := sum_le_sum hterm
  rw [sum_const, nsmul_eq_mul, hcard] at h2
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  nlinarith [sqrt_nonneg (1 - m a₀)]

end PrimeField

end B0139
