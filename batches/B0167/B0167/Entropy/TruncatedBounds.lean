module

public import B0167.Entropy.Truncated

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {M : ℝ}

theorem log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem truncWeight_le_of_le_four (hM : 1 ≤ M) {A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x)
    (hx4 : x ≤ 4 * A) : truncWeight M A x ≤ (1 + log 16) * (x - A) ^ 2 := by
  rw [truncWeight_of_ne hA.ne']
  have h : truncLog M (x / A) ≤ 1 + log 16 := by
    refine truncLog_le_of_sq_le hM (by norm_num) ?_
    have h0 : 0 ≤ x / A := div_nonneg hx hA.le
    have h1 : x / A ≤ 4 := (div_le_iff₀ hA).2 (by linarith)
    nlinarith
  calc (x - A) ^ 2 * truncLog M (x / A) ≤ (x - A) ^ 2 * (1 + log 16) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = (1 + log 16) * (x - A) ^ 2 := by ring

theorem truncWeight_le_of_four_lt (hM : 1 ≤ M) {A a x : ℝ} (hA : 0 < A) (ha0 : 0 ≤ a)
    (ha : a ≤ 2 * A) (hx : 4 * A < x) :
    truncWeight M A x ≤ 4 * (1 + log 4) * truncWeight M a x := by
  have hl4 : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
  have hLA := one_le_truncLog M (x / A)
  rw [truncWeight_of_ne hA.ne']
  by_cases ha0' : a = 0
  · rw [ha0', truncWeight_zero]
    have h1 : (x - A) ^ 2 ≤ x ^ 2 := by nlinarith
    have h2 := truncLog_le_one_add_log hM (x / A)
    have h3 : (x - A) ^ 2 * truncLog M (x / A) ≤ x ^ 2 * (1 + log M) :=
      mul_le_mul h1 h2 (by linarith) (sq_nonneg x)
    have h4 : 0 ≤ x ^ 2 * (1 + log M) :=
      mul_nonneg (sq_nonneg x) (by linarith [Real.log_nonneg hM])
    nlinarith
  have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha0')
  rw [truncWeight_of_ne ha0']
  have h1 : (x - A) ^ 2 ≤ 4 * (x - a) ^ 2 := by
    have h1a : x - A ≤ 2 * (x - a) := by linarith
    have h1b : 0 ≤ x - A := by linarith
    nlinarith
  have hxa : x / A ≤ 2 * (x / a) := by
    rw [div_le_iff₀ hA]
    have e : 2 * (x / a) * A = x * (2 * A / a) := by ring
    rw [e]
    have hc : 1 ≤ 2 * A / a := by rw [le_div_iff₀ hapos]; linarith
    nlinarith
  have hL : truncLog M (x / A) ≤ truncLog M (x / a) + 2 * log 2 :=
    (truncLog_mono hM (div_nonneg (by linarith) hA.le) hxa).trans (truncLog_mul_le hM one_le_two)
  have hLa := one_le_truncLog M (x / a)
  have hL' : truncLog M (x / A) ≤ (1 + log 4) * truncLog M (x / a) := by
    rw [log_four_eq]
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  calc (x - A) ^ 2 * truncLog M (x / A)
      ≤ (4 * (x - a) ^ 2) * ((1 + log 4) * truncLog M (x / a)) :=
        mul_le_mul h1 hL' (by linarith) (by positivity)
    _ = 4 * (1 + log 4) * ((x - a) ^ 2 * truncLog M (x / a)) := by ring

theorem truncWeight_le_of_le_two (hM : 1 ≤ M) {A a x : ℝ} (hA : 0 < A) (ha : 2 * A < a)
    (hx0 : 0 ≤ x) (hx : x ≤ 2 * a) :
    truncWeight M A x ≤ (1 + 2 * log (2 * a / A)) * (x - A) ^ 2 := by
  rw [truncWeight_of_ne hA.ne']
  have hc : 1 ≤ 2 * a / A := by rw [le_div_iff₀ hA]; linarith
  have h : truncLog M (x / A) ≤ 1 + log ((2 * a / A) ^ 2) := by
    refine truncLog_le_of_sq_le hM (one_le_pow₀ hc) ?_
    have h0 : 0 ≤ x / A := div_nonneg hx0 hA.le
    have h1 : x / A ≤ 2 * a / A := div_le_div_of_nonneg_right hx hA.le
    exact pow_le_pow_left₀ h0 h1 2
  rw [Real.log_pow] at h
  push_cast at h
  calc (x - A) ^ 2 * truncLog M (x / A) ≤ (x - A) ^ 2 * (1 + 2 * log (2 * a / A)) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = (1 + 2 * log (2 * a / A)) * (x - A) ^ 2 := by ring

theorem truncWeight_le_of_two_lt (hM : 1 ≤ M) {A a x : ℝ} (hA : 0 < A) (ha : 2 * A < a)
    (hx : 2 * a < x) :
    truncWeight M A x ≤ 4 * truncWeight M a x + 8 * log (a / A) * x ^ 2 := by
  have hapos : 0 < a := by linarith
  rw [truncWeight_of_ne hA.ne', truncWeight_of_ne hapos.ne']
  have hc : 1 ≤ a / A := by rw [le_div_iff₀ hA]; linarith
  have hlc : 0 ≤ log (a / A) := Real.log_nonneg hc
  have e : x / A = a / A * (x / a) := by field_simp
  have hL : truncLog M (x / A) ≤ truncLog M (x / a) + 2 * log (a / A) := by
    rw [e]
    exact truncLog_mul_le hM hc
  have h1 : (x - A) ^ 2 ≤ 4 * (x - a) ^ 2 := by
    have h1a : x - A ≤ 2 * (x - a) := by linarith
    have h1b : 0 ≤ x - A := by linarith
    nlinarith
  have h2 : (x - a) ^ 2 ≤ x ^ 2 := by nlinarith
  have hLA := one_le_truncLog M (x / A)
  have h3 : (x - A) ^ 2 * truncLog M (x / A) ≤
      4 * (x - a) ^ 2 * (truncLog M (x / a) + 2 * log (a / A)) :=
    mul_le_mul h1 hL (by linarith) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * log (a / A))
  nlinarith

variable {ι : Type} [Fintype ι]

theorem sum_mul_sq_l2Norm_eq_zero {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h0 : l2Norm p g = 0) :
    ∑ i, p i * g i ^ 2 = 0 := by
  rw [← l2Norm_sq (g := g) hp, h0]
  ring

theorem truncatedEnergy_le (hM : 1 ≤ M) {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hg : ∀ i, 0 ≤ g i) {a : ℝ} (ha : 0 ≤ a) :
    truncatedEnergy M p g ≤ 18 * ∑ i, p i * truncWeight M a (g i) := by
  have hA2 := l2Norm_sq (g := g) hp
  have hA0 := l2Norm_nonneg p g
  have hE0 : 0 ≤ ∑ i, p i * truncWeight M a (g i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (truncWeight_nonneg hM _ _)
  have hEsq : ∑ i, p i * (g i - a) ^ 2 ≤ ∑ i, p i * truncWeight M a (g i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sq_sub_le_truncWeight hM _ _) (hp i)
  have hlM : 0 ≤ log M := Real.log_nonneg hM
  rcases hA0.eq_or_lt with h0 | hApos
  · have hs := sum_mul_sq_l2Norm_eq_zero hp h0.symm
    unfold truncatedEnergy
    rw [← h0]
    simp only [truncWeight_zero]
    have e : ∑ i, p i * (g i ^ 2 * (1 + log M)) = (1 + log M) * ∑ i, p i * g i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hs]
    linarith
  have hm0 : 0 ≤ ∑ i, p i * g i := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hg i)
  have hmA := sum_mul_le_l2Norm hp hp1 hg
  have hsA := sum_mul_sq_sub_l2Norm (g := g) hp hp1
  have h2 := sum_mul_sq_sub_le_two_mul hp hp1 hg a
  unfold truncatedEnergy
  set A := l2Norm p g with hA
  rcases le_or_gt a (2 * A) with hle | hgt
  · have hpt : ∀ i, truncWeight M A (g i) ≤
        (1 + log 16) * (g i - A) ^ 2 + 4 * (1 + log 4) * truncWeight M a (g i) := fun i => by
      have hB := truncWeight_nonneg hM a (g i)
      have hl4 : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
      have hl16 : 0 ≤ log 16 := Real.log_nonneg (by norm_num)
      rcases le_or_gt (g i) (4 * A) with h4 | h4
      · have := truncWeight_le_of_le_four hM hApos (hg i) h4
        nlinarith
      · have := truncWeight_le_of_four_lt hM hApos ha hle h4
        nlinarith [sq_nonneg (g i - A)]
    have hsum : ∑ i, p i * truncWeight M A (g i) ≤
        (1 + log 16) * ∑ i, p i * (g i - A) ^ 2 +
          4 * (1 + log 4) * ∑ i, p i * truncWeight M a (g i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (hpt i) (hp i)
      linarith
    have hc1 : (1 + log 16) * ∑ i, p i * (g i - A) ^ 2 ≤
        2 * (1 + log 16) * ∑ i, p i * truncWeight M a (g i) := by
      have hl16 : 0 ≤ 1 + log 16 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]
      nlinarith
    have hn : 2 * (1 + log 16) + 4 * (1 + log 4) ≤ 18 := by
      linarith [log_sixteen_lt, log_four_lt]
    nlinarith
  · have hpt : ∀ i, truncWeight M A (g i) ≤ (1 + 2 * log (2 * a / A)) * (g i - A) ^ 2 +
        4 * truncWeight M a (g i) + 8 * log (a / A) * g i ^ 2 := fun i => by
      have hB := truncWeight_nonneg hM a (g i)
      have hc : 1 ≤ a / A := by rw [le_div_iff₀ hApos]; linarith
      have hc2 : 1 ≤ 2 * a / A := by rw [le_div_iff₀ hApos]; linarith
      have hl1 := Real.log_nonneg hc
      have hl2 := Real.log_nonneg hc2
      rcases le_or_gt (g i) (2 * a) with h4 | h4
      · have := truncWeight_le_of_le_two hM hApos hgt (hg i) h4
        nlinarith [sq_nonneg (g i)]
      · have := truncWeight_le_of_two_lt hM hApos hgt h4
        nlinarith [sq_nonneg (g i - A)]
    have hsum : ∑ i, p i * truncWeight M A (g i) ≤
        (1 + 2 * log (2 * a / A)) * ∑ i, p i * (g i - A) ^ 2 +
          4 * ∑ i, p i * truncWeight M a (g i) + 8 * log (a / A) * ∑ i, p i * g i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (hpt i) (hp i)
      linarith
    have hsq : ∑ i, p i * (g i - A) ^ 2 ≤ 2 * A ^ 2 := by
      rw [hsA]
      nlinarith
    have hEa : a ^ 2 / 4 ≤ ∑ i, p i * truncWeight M a (g i) := by
      refine le_trans ?_ hEsq
      have e : ∑ i, p i * (g i - a) ^ 2 = A ^ 2 - 2 * a * ∑ i, p i * g i + a ^ 2 := by
        have : ∀ i, p i * (g i - a) ^ 2 = p i * g i ^ 2 - 2 * a * (p i * g i) + a ^ 2 * p i :=
          fun i => by ring
        rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hA2]
        ring
      rw [e]
      nlinarith
    have hlog2 : log (2 * a / A) = log 2 + log (a / A) := by
      rw [mul_div_assoc, Real.log_mul two_ne_zero (div_pos (by linarith) hApos).ne']
    have hlogc : log (a / A) ≤ log 2 + a / (2 * A) - 1 := by
      have e : a / A = 2 * (a / (2 * A)) := by field_simp
      rw [e, Real.log_mul two_ne_zero (div_pos (by linarith) (by linarith)).ne']
      linarith [Real.log_le_sub_one_of_pos
        (div_pos (by linarith : 0 < a) (by linarith : 0 < 2 * A))]
    have hc0 : 0 ≤ log (a / A) := Real.log_nonneg (by rw [le_div_iff₀ hApos]; linarith)
    have hq : (a / (2 * A)) * A ^ 2 = a * A / 2 := by field_simp
    have hl2 := Real.log_two_lt_d9
    have hkey : (1 + 2 * log (2 * a / A)) * (2 * A ^ 2) + 8 * log (a / A) * A ^ 2 ≤
        14 * (a ^ 2 / 4) := by
      rw [hlog2]
      have h1 : 12 * log (a / A) * A ^ 2 ≤ 12 * (log 2 + a / (2 * A) - 1) * A ^ 2 := by
        have := mul_le_mul_of_nonneg_right hlogc (sq_nonneg A)
        nlinarith
      have h2 : 12 * (log 2 + a / (2 * A) - 1) * A ^ 2 =
          12 * (log 2 - 1) * A ^ 2 + 6 * (a * A) := by
        rw [show 12 * (log 2 + a / (2 * A) - 1) * A ^ 2 =
          12 * (log 2 - 1) * A ^ 2 + 12 * ((a / (2 * A)) * A ^ 2) by ring, hq]
        ring
      nlinarith
    have hlA2 : 0 ≤ 1 + 2 * log (2 * a / A) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * a / A by rw [le_div_iff₀ hApos]; linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_left hsq hlA2
    rw [← hA2] at hsum
    nlinarith

theorem truncatedEnergy_le_of_le (hM : 1 ≤ M) {p p' g : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (_hp' : ∀ i, 0 ≤ p' i) (hg : ∀ i, 0 ≤ g i) {Λ : ℝ}
    (h : ∀ i, p i ≤ Λ * p' i) :
    truncatedEnergy M p g ≤ 18 * Λ * truncatedEnergy M p' g := by
  refine (truncatedEnergy_le hM hp hp1 hg (l2Norm_nonneg p' g)).trans ?_
  unfold truncatedEnergy
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_right (h i) (truncWeight_nonneg hM (l2Norm p' g) (g i))
  linarith

theorem sq_sum_mul_le_of_support {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, p i * g i) ^ 2 ≤
      (∑ i, (if 0 < g i then p i else 0)) * ∑ i, p i * g i ^ 2 := by
  set s := ∑ i, (if 0 < g i then p i else 0) with hs
  have hite : ∀ i, 0 ≤ (if 0 < g i then p i else 0) := fun i => by
    split_ifs
    · exact hp i
    · exact le_rfl
  have e1 : ∑ i, p i * g i = ∑ i, (if 0 < g i then p i else 0) * g i :=
    Finset.sum_congr rfl fun i _ => by
      split_ifs with h
      · rfl
      · rw [le_antisymm (not_lt.1 h) (hg i), mul_zero, mul_zero]
  have e2 : ∑ i, p i * g i ^ 2 = ∑ i, (if 0 < g i then p i else 0) * g i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      split_ifs with h
      · rfl
      · rw [le_antisymm (not_lt.1 h) (hg i)]
        ring
  rw [e1, e2]
  set m := ∑ i, (if 0 < g i then p i else 0) * g i with hm
  set Q := ∑ i, (if 0 < g i then p i else 0) * g i ^ 2 with hQ
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => hite i
  rcases hs0.eq_or_lt with h0 | hpos
  · have hz : ∀ i, (if 0 < g i then p i else 0) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hite i).1 h0.symm i (mem_univ i)
    have : m = 0 := Finset.sum_eq_zero fun i _ => by rw [hz i, zero_mul]
    rw [this, ← h0]
    ring_nf
    exact le_rfl
  have hv : 0 ≤ ∑ i, (if 0 < g i then p i else 0) * (g i - m / s) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hite i) (sq_nonneg _)
  have e : ∑ i, (if 0 < g i then p i else 0) * (g i - m / s) ^ 2 =
      Q - 2 * (m / s) * m + (m / s) ^ 2 * s := by
    have : ∀ i, (if 0 < g i then p i else 0) * (g i - m / s) ^ 2 =
        (if 0 < g i then p i else 0) * g i ^ 2 - 2 * (m / s) * ((if 0 < g i then p i else 0) *
          g i) + (m / s) ^ 2 * (if 0 < g i then p i else 0) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [e] at hv
  have e3 : Q - 2 * (m / s) * m + (m / s) ^ 2 * s = Q - m ^ 2 / s := by
    field_simp
    ring
  rw [e3, sub_nonneg, div_le_iff₀ hpos] at hv
  linarith

theorem truncatedEnergy_ge_of_support (hM : 1 ≤ M) {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hg : ∀ i, 0 ≤ g i) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2)
    (hsupp : ∑ i, (if 0 < g i then p i else 0) ≤ q) :
    l2Norm p g ^ 2 * (1 + min (log (1 / q)) (log M)) / 50 ≤ truncatedEnergy M p g := by
  have hA2 := l2Norm_sq (g := g) hp
  have hA0 := l2Norm_nonneg p g
  have hΦ0 := truncatedEnergy_nonneg hM hp g
  have hlM : 0 ≤ log M := Real.log_nonneg hM
  have hlq : 0 ≤ log (1 / q) := Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith)
  set mq := min (log (1 / q)) (log M) with hmq
  have hmin0 : 0 ≤ mq := le_min hlq hlM
  rcases hA0.eq_or_lt with h0 | hApos
  · rw [← h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div]
    exact hΦ0
  have hm0 : 0 ≤ ∑ i, p i * g i := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hg i)
  have hcs := sq_sum_mul_le_of_support hp hg
  have hsA := sum_mul_sq_sub_l2Norm (g := g) hp hp1
  have hΦsq := sum_mul_sq_sub_le_truncatedEnergy hM (g := g) hp
  have hsupp0 : 0 ≤ ∑ i, (if 0 < g i then p i else 0) :=
    Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact hp i
      · exact le_rfl
  unfold truncatedEnergy at hΦ0 ⊢
  unfold truncatedEnergy at hΦsq
  set A := l2Norm p g with hA
  rcases lt_or_ge (1 / 4) q with hq4 | hq4
  · have hm2 : (∑ i, p i * g i) ^ 2 ≤ A ^ 2 / 2 := by
      rw [← hA2] at hcs
      have := mul_le_mul_of_nonneg_right hsupp (sq_nonneg A)
      nlinarith
    have hm7 : ∑ i, p i * g i ≤ 0.7072 * A := by nlinarith
    have hl : mq ≤ log 4 := by
      refine (min_le_left _ _).trans (Real.log_le_log (by positivity) ?_)
      rw [div_le_iff₀ hq0]
      linarith
    have hl4 := log_four_lt
    rw [hsA] at hΦsq
    nlinarith
  · set c := A ^ 2 / (2 * q) with hc
    have hc2 : 2 * A ^ 2 ≤ c := by
      rw [hc, le_div_iff₀ (by positivity)]
      nlinarith
    have hsplit : ∀ i, p i * g i ^ 2 = (if c ≤ g i ^ 2 then p i * g i ^ 2 else 0) +
        (if c ≤ g i ^ 2 then 0 else p i * g i ^ 2) := fun i => by
      split_ifs <;> ring
    have hsmall : ∀ i, (if c ≤ g i ^ 2 then 0 else p i * g i ^ 2) ≤
        (if 0 < g i then p i else 0) * c := fun i => by
      split_ifs with h1 h2 h2
      · exact mul_nonneg (hp i) (by positivity)
      · rw [zero_mul]
      · have := mul_le_mul_of_nonneg_left (not_le.1 h1).le (hp i)
        linarith
      · rw [le_antisymm (not_lt.1 h2) (hg i)]
        simp
    have hS : A ^ 2 / 2 ≤ ∑ i, (if c ≤ g i ^ 2 then p i * g i ^ 2 else 0) := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ univ) => hsmall i
      rw [← Finset.sum_mul] at h1
      have h2 : (∑ i, (if 0 < g i then p i else 0)) * c ≤ q * c :=
        mul_le_mul_of_nonneg_right hsupp (by positivity)
      have h3 : q * c = A ^ 2 / 2 := by
        rw [hc]
        field_simp
      have h4 : A ^ 2 = ∑ i, (if c ≤ g i ^ 2 then p i * g i ^ 2 else 0) +
          ∑ i, (if c ≤ g i ^ 2 then 0 else p i * g i ^ 2) := by
        rw [hA2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hsplit i
      linarith
    have hlog : mq / 2 ≤ min (log (1 / (2 * q))) (log M) := by
      have e : log (1 / (2 * q)) = log (1 / q) - log 2 := by
        rw [show 1 / (2 * q) = (1 / q) / 2 by field_simp, Real.log_div (by positivity) two_ne_zero]
      have h4 : log 4 ≤ log (1 / q) := Real.log_le_log (by norm_num) (by
        rw [le_div_iff₀ hq0]
        linarith)
      rw [log_four_eq] at h4
      refine le_min ?_ ?_
      · rw [e]
        have := min_le_left (log (1 / q)) (log M)
        linarith
      · have := min_le_right (log (1 / q)) (log M)
        linarith
    have hpt : ∀ i, (if c ≤ g i ^ 2 then p i * g i ^ 2 else 0) * (0.0857 * ((1 + mq) / 2)) ≤
        p i * truncWeight M A (g i) := fun i => by
      split_ifs with h
      · rw [truncWeight_of_ne hApos.ne']
        have hgA : 2 * A ^ 2 ≤ g i ^ 2 := hc2.trans h
        have hg7 : A ≤ 0.7072 * g i := by nlinarith [hg i]
        have hsq : 0.0857 * g i ^ 2 ≤ (g i - A) ^ 2 := by nlinarith [hg i]
        have ht : (1 + mq) / 2 ≤ truncLog M (g i / A) := by
          have hmn : min (1 / (2 * q)) M ≤ min ((g i / A) ^ 2) M := by
            refine min_le_min_right _ ?_
            rw [div_pow, le_div_iff₀ (by positivity)]
            have : A ^ 2 / (2 * q) ≤ g i ^ 2 := h
            rw [div_le_iff₀ (by positivity)] at this
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            linarith
          have hm1 : 1 ≤ min (1 / (2 * q)) M :=
            le_min (by rw [le_div_iff₀ (by positivity)]; linarith) hM
          have hp1' := posLog_le_posLog (by linarith) hmn
          rw [posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hm1)] at hp1'
          have hlm : min (log (1 / (2 * q))) (log M) ≤ log (min (1 / (2 * q)) M) := by
            rcases le_total (1 / (2 * q)) M with h5 | h5
            · rw [min_eq_left h5]
              exact min_le_left _ _
            · rw [min_eq_right h5]
              exact min_le_right _ _
          unfold truncLog
          linarith
        have hT := one_le_truncLog M (g i / A)
        have h1 := mul_le_mul hsq ht (by positivity) (sq_nonneg _)
        have hpi := hp i
        calc p i * g i ^ 2 * (0.0857 * ((1 + mq) / 2)) =
            p i * (0.0857 * g i ^ 2 * ((1 + mq) / 2)) := by ring
          _ ≤ p i * ((g i - A) ^ 2 * truncLog M (g i / A)) :=
            mul_le_mul_of_nonneg_left h1 hpi
      · rw [zero_mul]
        exact mul_nonneg (hp i) (truncWeight_nonneg hM _ _)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) => hpt i
    rw [← Finset.sum_mul] at hsum
    have hfin : A ^ 2 / 2 * (0.0857 * ((1 + mq) / 2)) ≤
        (∑ i, (if c ≤ g i ^ 2 then p i * g i ^ 2 else 0)) * (0.0857 * ((1 + mq) / 2)) :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    nlinarith

theorem ent_sq_eq_sum {ι : Type} [Fintype ι] {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hA : 0 < l2Norm p g) :
    ent p (fun i => g i ^ 2) = ∑ i, p i * (g i ^ 2 * log (g i ^ 2 / l2Norm p g ^ 2) -
      g i ^ 2 + l2Norm p g ^ 2) := by
  have hA2 := l2Norm_sq (g := g) hp
  unfold ent
  rw [← hA2]
  have hA2' : 0 < l2Norm p g ^ 2 := by positivity
  have e : ∀ i, p i * (g i ^ 2 * log (g i ^ 2 / l2Norm p g ^ 2) - g i ^ 2 + l2Norm p g ^ 2) =
      p i * (g i ^ 2 * log (g i ^ 2)) - p i * g i ^ 2 * log (l2Norm p g ^ 2) -
        p i * g i ^ 2 + l2Norm p g ^ 2 * p i := fun i => by
    rcases (sq_nonneg (g i)).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
      ring
    · rw [Real.log_div hpos.ne' hA2'.ne']
      ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp1, ← hA2]
  ring

theorem one_add_posLog_le {t R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) (ht : 0 ≤ t)
    (htR : t ^ 2 ≤ R) : 1 + posLog t ≤ truncLog M t + posLog (R / M) := by
  have hp0 := posLog_nonneg (x := R / M)
  rcases le_total t 1 with h1 | h1
  · have : posLog t = 0 := by
      rw [posLog_eq_zero_iff, abs_of_nonneg ht]
      exact h1
    rw [this]
    linarith [one_le_truncLog M t]
  have hlt : posLog t = log t := posLog_eq_log (by rw [abs_of_nonneg ht]; exact h1)
  have hl0 : 0 ≤ log t := Real.log_nonneg h1
  have hlt2 : log (t ^ 2) = 2 * log t := by
    rw [Real.log_pow]
    push_cast
    ring
  unfold truncLog
  rcases le_total (t ^ 2) M with h2 | h2
  · have e : posLog (t ^ 2) = log (t ^ 2) :=
      posLog_eq_log (by rw [abs_of_nonneg (sq_nonneg t)]; nlinarith)
    rw [min_eq_left h2, e, hlt2, hlt]
    linarith
  · have e : posLog M = log M := posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hM)
    rw [min_eq_right h2, e, hlt]
    have hM0 : 0 < M := by linarith
    have h3 : log (R / M) ≤ posLog (R / M) := le_max_right _ _
    rw [Real.log_div (by linarith) hM0.ne'] at h3
    have h4 : log (t ^ 2) ≤ log R := Real.log_le_log (by nlinarith) htR
    rw [hlt2] at h4
    linarith

theorem ent_sq_le_truncatedEnergy (hM : 1 ≤ M) {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hg : ∀ i, 0 ≤ g i) {R : ℝ} (hR : 1 ≤ R)
    (hgR : ∀ i, g i ^ 2 ≤ R * l2Norm p g ^ 2) :
    ent p (fun i => g i ^ 2) ≤
      2 * truncatedEnergy M p g + 4 * posLog (R / M) * variance p g := by
  have hA2 := l2Norm_sq (g := g) hp
  have hΦ0 := truncatedEnergy_nonneg hM hp g
  have hv0 : 0 ≤ variance p g :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hpl := posLog_nonneg (x := R / M)
  rcases (l2Norm_nonneg p g).eq_or_lt with h0 | hApos
  · have hs := sum_mul_sq_l2Norm_eq_zero hp h0.symm
    have hz : ∀ i, p i * g i ^ 2 = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)).1 hs i
        (mem_univ i)
    have he : ent p (fun i => g i ^ 2) = 0 := by
      unfold ent
      rw [hs]
      have : ∑ i, p i * (g i ^ 2 * log (g i ^ 2)) = 0 := Finset.sum_eq_zero fun i _ => by
        rw [← mul_assoc, hz i, zero_mul]
      rw [this]
      simp
    rw [he]
    positivity
  rw [ent_sq_eq_sum hp hp1 hApos]
  have hsq := sum_mul_sq_sub_le_two_mul hp hp1 hg (∑ i, p i * g i)
  have hpt : ∀ i, g i ^ 2 * log (g i ^ 2 / l2Norm p g ^ 2) - g i ^ 2 + l2Norm p g ^ 2 ≤
      2 * truncWeight M (l2Norm p g) (g i) + 2 * posLog (R / M) * (g i - l2Norm p g) ^ 2 :=
    fun i => by
      have h1 := sq_mul_log_sub_le hApos (hg i)
      have ht : (g i / l2Norm p g) ^ 2 ≤ R := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        exact hgR i
      have h2 := one_add_posLog_le hM hR (div_nonneg (hg i) hApos.le) ht
      rw [truncWeight_of_ne hApos.ne']
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * (g i - l2Norm p g) ^ 2)
      nlinarith
  have hsum : ∑ i, p i * (g i ^ 2 * log (g i ^ 2 / l2Norm p g ^ 2) - g i ^ 2 +
      l2Norm p g ^ 2) ≤ 2 * truncatedEnergy M p g +
        2 * posLog (R / M) * ∑ i, p i * (g i - l2Norm p g) ^ 2 := by
    unfold truncatedEnergy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (hpt i) (hp i)
    linarith
  have hvar : ∑ i, p i * (g i - l2Norm p g) ^ 2 ≤ 2 * variance p g := hsq
  have := mul_le_mul_of_nonneg_left hvar (by positivity : (0 : ℝ) ≤ 2 * posLog (R / M))
  linarith

end

end B0167
