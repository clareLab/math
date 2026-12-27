module

public import B0167.Entropy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

def truncLog (M t : ℝ) : ℝ := 1 + posLog (min (t ^ 2) M)

def truncWeight (M a x : ℝ) : ℝ :=
  if a = 0 then x ^ 2 * (1 + log M) else (x - a) ^ 2 * truncLog M (x / a)

def l2Norm {ι : Type} [Fintype ι] (p g : ι → ℝ) : ℝ := √(∑ i, p i * g i ^ 2)

def truncatedEnergy {ι : Type} [Fintype ι] (M : ℝ) (p g : ι → ℝ) : ℝ :=
  ∑ i, p i * truncWeight M (l2Norm p g) (g i)

def variance {ι : Type} [Fintype ι] (p g : ι → ℝ) : ℝ :=
  ∑ i, p i * (g i - ∑ j, p j * g j) ^ 2

variable {M : ℝ}

theorem one_le_truncLog (M t : ℝ) : 1 ≤ truncLog M t := by
  unfold truncLog
  linarith [posLog_nonneg (x := min (t ^ 2) M)]

theorem truncLog_le_of_le {t c : ℝ} (hM : 1 ≤ M) (hc : 1 ≤ c) (h : min (t ^ 2) M ≤ c) :
    truncLog M t ≤ 1 + log c := by
  unfold truncLog
  have h0 : -1 ≤ min (t ^ 2) M := le_min (by nlinarith [sq_nonneg t]) (by linarith)
  have h1 := posLog_le_posLog h0 h
  have h2 : posLog c = log c := posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hc)
  rw [h2] at h1
  linarith

theorem truncLog_le_one_add_log (hM : 1 ≤ M) (t : ℝ) : truncLog M t ≤ 1 + log M :=
  truncLog_le_of_le hM hM (min_le_right _ _)

theorem truncLog_le_of_sq_le {t c : ℝ} (hM : 1 ≤ M) (hc : 1 ≤ c) (h : t ^ 2 ≤ c) :
    truncLog M t ≤ 1 + log c :=
  truncLog_le_of_le hM hc ((min_le_left _ _).trans h)

theorem truncLog_mono {s t : ℝ} (hM : 1 ≤ M) (hs : 0 ≤ s) (hst : s ≤ t) :
    truncLog M s ≤ truncLog M t := by
  unfold truncLog
  have h0 : -1 ≤ min (s ^ 2) M := le_min (by nlinarith [sq_nonneg s]) (by linarith)
  have h1 : min (s ^ 2) M ≤ min (t ^ 2) M :=
    min_le_min_right _ (pow_le_pow_left₀ hs hst 2)
  linarith [posLog_le_posLog h0 h1]

theorem posLog_sq_mul_le {c u : ℝ} (hc : 1 ≤ c) (_hu : 0 ≤ u) :
    posLog (c ^ 2 * u) ≤ 2 * log c + posLog u := by
  have h1 := posLog_mul (x := c ^ 2) (y := u)
  have h2 : posLog (c ^ 2) = 2 * log c := by
    rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; nlinarith), Real.log_pow]
    push_cast
    ring
  linarith

theorem truncLog_mul_le {c t : ℝ} (hM : 1 ≤ M) (hc : 1 ≤ c) :
    truncLog M (c * t) ≤ truncLog M t + 2 * log c := by
  unfold truncLog
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have h0 : -1 ≤ min ((c * t) ^ 2) M := le_min (by nlinarith [sq_nonneg (c * t)]) (by linarith)
  have hle : min ((c * t) ^ 2) M ≤ c ^ 2 * min (t ^ 2) M := by
    rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ c ^ 2)]
    refine min_le_min (le_of_eq (by ring)) ?_
    nlinarith
  have h1 := posLog_le_posLog h0 hle
  have h2 := posLog_sq_mul_le hc (le_min (sq_nonneg t) (by linarith : (0 : ℝ) ≤ M))
  linarith

theorem truncLog_eq_one {t : ℝ} (hM : 1 ≤ M) (ht : t ^ 2 ≤ 1) : truncLog M t = 1 := by
  unfold truncLog
  have h : posLog (min (t ^ 2) M) = 0 := by
    rw [posLog_eq_zero_iff, abs_le]
    constructor
    · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (le_min (sq_nonneg t) (by linarith))
    · exact (min_le_left _ _).trans ht
  rw [h, add_zero]

theorem truncLog_le_two_mul {M' t : ℝ} (hM : 1 ≤ M) (hM' : 1 ≤ M') (hMM : M' ≤ M ^ 2) :
    truncLog M' t ≤ 2 * truncLog M t := by
  by_cases ht : t ^ 2 ≤ 1
  · rw [truncLog_eq_one hM' ht, truncLog_eq_one hM ht]
    norm_num
  push Not at ht
  set u := min (t ^ 2) M with hu
  have hu1 : 1 ≤ u := le_min ht.le hM
  have hle : min (t ^ 2) M' ≤ u ^ 2 := by
    rcases le_total (t ^ 2) M with h | h
    · have : u = t ^ 2 := min_eq_left h
      rw [this]
      exact (min_le_left _ _).trans (by nlinarith)
    · have : u = M := min_eq_right h
      rw [this]
      exact (min_le_right _ _).trans hMM
  have h0 : -1 ≤ min (t ^ 2) M' := le_min (by nlinarith [sq_nonneg t]) (by linarith)
  have h1 := posLog_le_posLog h0 hle
  have h2 : posLog (u ^ 2) = 2 * posLog u := by
    rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; nlinarith),
      posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hu1), Real.log_pow]
    push_cast
    ring
  unfold truncLog
  rw [← hu]
  have h3 := posLog_nonneg (x := u)
  linarith

theorem truncWeight_nonneg (hM : 1 ≤ M) (a x : ℝ) : 0 ≤ truncWeight M a x := by
  unfold truncWeight
  have hl : 0 ≤ log M := Real.log_nonneg hM
  split_ifs
  · positivity
  · exact mul_nonneg (sq_nonneg _) (by linarith [one_le_truncLog M (x / a)])

theorem truncWeight_zero (M x : ℝ) : truncWeight M 0 x = x ^ 2 * (1 + log M) := by
  unfold truncWeight
  rw [ite_eq_left rfl]

theorem truncWeight_of_ne {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    truncWeight M a x = (x - a) ^ 2 * truncLog M (x / a) := by
  unfold truncWeight
  rw [ite_eq_right ha]

theorem sq_sub_le_truncWeight (hM : 1 ≤ M) (a x : ℝ) : (x - a) ^ 2 ≤ truncWeight M a x := by
  by_cases ha : a = 0
  · rw [ha, truncWeight_zero, sub_zero]
    have := Real.log_nonneg hM
    nlinarith [sq_nonneg x]
  · rw [truncWeight_of_ne ha]
    have := one_le_truncLog M (x / a)
    nlinarith [sq_nonneg (x - a)]

theorem truncWeight_le (hM : 1 ≤ M) (a x : ℝ) :
    truncWeight M a x ≤ (1 + log M) * (x - a) ^ 2 := by
  by_cases ha : a = 0
  · rw [ha, truncWeight_zero, sub_zero]
    ring_nf
    exact le_rfl
  · rw [truncWeight_of_ne ha]
    have := truncLog_le_one_add_log hM (x / a)
    nlinarith [sq_nonneg (x - a)]

theorem log_four_lt : log 4 < 1.3863 := by
  have h : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [Real.log_two_lt_d9]

theorem log_sixteen_lt : log 16 < 2.7726 := by
  have h : log 16 = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [Real.log_two_lt_d9]

theorem truncWeight_le_add (hM : 1 ≤ M) {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    truncWeight M a x ≤ 10 * truncWeight M a y + 4 * (1 + log M) * (x - y) ^ 2 := by
  have hl : 0 ≤ log M := Real.log_nonneg hM
  have hBy := truncWeight_nonneg hM a y
  by_cases h : |x - a| ≤ 2 * |x - y|
  · have h1 := truncWeight_le hM a x
    have h2 : (x - a) ^ 2 ≤ 4 * (x - y) ^ 2 := by
      have h3 := mul_nonneg (sub_nonneg.2 h)
        (add_nonneg (abs_nonneg (x - a)) (by positivity : (0 : ℝ) ≤ 2 * |x - y|))
      have e1 := sq_abs (x - a)
      have e2 := sq_abs (x - y)
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + log M)
    linarith
  push Not at h
  have hya : |x - a| < 2 * |y - a| := by linarith [abs_sub_le x y a]
  have hsq : (x - a) ^ 2 ≤ 4 * (y - a) ^ 2 := by
    have h3 := mul_nonneg (sub_nonneg.2 hya.le)
      (add_nonneg (abs_nonneg (x - a)) (by positivity : (0 : ℝ) ≤ 2 * |y - a|))
    have e1 := sq_abs (x - a)
    have e2 := sq_abs (y - a)
    nlinarith
  have hfin : truncWeight M a x ≤ 10 * truncWeight M a y := by
    by_cases ha0 : a = 0
    · rw [ha0, truncWeight_zero, truncWeight_zero]
      rw [ha0, sub_zero, sub_zero] at hsq
      have := mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ 1 + log M)
      nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 1 + log M)]
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    rw [truncWeight_of_ne ha0, truncWeight_of_ne ha0]
    have hLy := one_le_truncLog M (y / a)
    by_cases hxa : x ≤ a
    · have e : truncLog M (x / a) = 1 := by
        refine truncLog_eq_one hM ?_
        have h0 : 0 ≤ x / a := div_nonneg hx ha
        have h1 : x / a ≤ 1 := (div_le_one hapos).2 hxa
        nlinarith
      rw [e]
      have := mul_le_mul_of_nonneg_left hLy (sq_nonneg (y - a))
      have := mul_nonneg (sq_nonneg (y - a)) (by linarith : (0 : ℝ) ≤ truncLog M (y / a))
      linarith
    · push Not at hxa
      have habs : |x - a| = x - a := abs_of_pos (by linarith)
      rw [habs] at h
      have hyx : x / 2 ≤ y := by
        have := le_abs_self (x - y)
        linarith
      have hxy : x / a ≤ 2 * (y / a) := by
        calc x / a ≤ (2 * y) / a := div_le_div_of_nonneg_right (by linarith) ha
          _ = 2 * (y / a) := by ring
      have hL : truncLog M (x / a) ≤ truncLog M (y / a) + 2 * log 2 :=
        (truncLog_mono hM (div_nonneg hx ha) hxy).trans (truncLog_mul_le hM one_le_two)
      have hl2 : 2 * log 2 ≤ 1.3863 * truncLog M (y / a) := by
        have : 2 * log 2 = log 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast
          ring
        rw [this]
        linarith [log_four_lt]
      have hL' : truncLog M (x / a) ≤ 2.3863 * truncLog M (y / a) := by linarith
      have h1 : (x - a) ^ 2 * truncLog M (x / a) ≤
          4 * (y - a) ^ 2 * (2.3863 * truncLog M (y / a)) :=
        mul_le_mul hsq hL' (by linarith [one_le_truncLog M (x / a)]) (by positivity)
      have := mul_nonneg (sq_nonneg (y - a)) (by linarith : (0 : ℝ) ≤ truncLog M (y / a))
      linarith
  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * (1 + log M)) (sq_nonneg (x - y))]

theorem log_le_of_one_le {s : ℝ} (hs : 1 ≤ s) : 2 * s * log s ≤ s ^ 2 - 1 := by
  let G : ℝ → ℝ := fun x => (x - x⁻¹) / 2 - log x
  have hG : ∀ x, 0 < x → HasDerivAt G ((1 + (x ^ 2)⁻¹) / 2 - x⁻¹) x := by
    intro x hx
    have h1 := ((hasDerivAt_id' x).sub (hasDerivAt_inv hx.ne')).div_const 2
    have h2 := Real.hasDerivAt_log hx.ne'
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn G (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hG x (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => (hG x (lt_trans one_pos hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx0 : 0 < x := lt_trans one_pos hx
      have hx0' : x ≠ 0 := hx0.ne'
      rw [(hG x hx0).deriv]
      have e : (1 + (x ^ 2)⁻¹) / 2 - x⁻¹ = (x - 1) ^ 2 / (2 * x ^ 2) := by
        field_simp
        ring
      rw [e]
      positivity
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
  have hG1 : G 1 = 0 := by simp [G]
  rw [hG1] at h
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have : log s ≤ (s - s⁻¹) / 2 := by
    have := h
    simp only [G] at this
    linarith
  have hs0' : s ≠ 0 := hs0.ne'
  have e : 2 * s * ((s - s⁻¹) / 2) = s ^ 2 - 1 := by
    field_simp
  calc 2 * s * log s ≤ 2 * s * ((s - s⁻¹) / 2) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = s ^ 2 - 1 := e

theorem log_le_of_le_one {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) :
    log s ≤ -(1 - s) - (1 - s) ^ 2 / 2 := by
  let H : ℝ → ℝ := fun x => log x + (1 - x) + (1 - x) * (1 - x) / 2
  have hH : ∀ x, 0 < x → HasDerivAt H (x⁻¹ - 1 - (1 - x)) x := by
    intro x hx
    have h1 := Real.hasDerivAt_log hx.ne'
    have h2 := (hasDerivAt_id' x).const_sub (1 : ℝ)
    have h3 := (h2.mul h2).div_const 2
    exact ((h1.add h2).add h3).congr_deriv (by ring)
  have hmono : MonotoneOn H (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · exact fun x hx => (hH x hx.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun x hx => (hH x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      have hx0' : x ≠ 0 := hx.1.ne'
      rw [(hH x hx.1).deriv]
      have e : x⁻¹ - 1 - (1 - x) = (1 - x) ^ 2 / x := by
        field_simp
      rw [e]
      exact div_nonneg (sq_nonneg _) hx.1.le
  have h := hmono ⟨hs0, hs⟩ ⟨one_pos, le_rfl⟩ hs
  have hH1 : H 1 = 0 := by simp [H]
  rw [hH1] at h
  simp only [H] at h
  linarith

theorem sq_mul_log_sub_le {A g : ℝ} (hA : 0 < A) (hg : 0 ≤ g) :
    g ^ 2 * log (g ^ 2 / A ^ 2) - g ^ 2 + A ^ 2 ≤ 2 * (g - A) ^ 2 * (1 + posLog (g / A)) := by
  set s := g / A with hs
  have hs0 : 0 ≤ s := div_nonneg hg hA.le
  have hgs : g = s * A := by rw [hs]; field_simp
  have hA2 : 0 < A ^ 2 := by positivity
  rw [hgs]
  have e1 : (s * A) ^ 2 / A ^ 2 = s ^ 2 := by field_simp
  rw [e1]
  have key : s ^ 2 * log (s ^ 2) - s ^ 2 + 1 ≤ 2 * (s - 1) ^ 2 * (1 + posLog s) := by
    rcases hs0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    rcases le_total s 1 with h1 | h1
    · have hp : posLog s = 0 := by
        rw [posLog_eq_zero_iff, abs_of_nonneg hs0]
        exact h1
      rw [hp, Real.log_pow]
      push_cast
      have hl := log_le_of_le_one hpos h1
      have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
      have h3 : 2 * s ^ 2 * log s ≤ 2 * s ^ 2 * (-(1 - s) - (1 - s) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      nlinarith [pow_nonneg (sub_nonneg.2 h1) 4]
    · have hp : posLog s = log s := posLog_eq_log (by rw [abs_of_nonneg hs0]; exact h1)
      rw [hp, Real.log_pow]
      push_cast
      have hl := log_le_of_one_le h1
      have hL0 : 0 ≤ log s := Real.log_nonneg h1
      have h3 := mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ 2 * s - 1)
      have h4 : 0 ≤ (s - 1) ^ 3 := pow_nonneg (by linarith) 3
      have h5 : 0 ≤ s * (2 * (s - 1) ^ 2 * (1 + log s) - (s ^ 2 * (2 * log s) - s ^ 2 + 1)) := by
        nlinarith
      have hsp : 0 < s := lt_of_lt_of_le one_pos h1
      have h6 := (mul_nonneg_iff_of_pos_left hsp).1 h5
      linarith
  have e2 : (s * A) ^ 2 * log (s ^ 2) - (s * A) ^ 2 + A ^ 2 =
      A ^ 2 * (s ^ 2 * log (s ^ 2) - s ^ 2 + 1) := by ring
  have e3 : 2 * (s * A - A) ^ 2 * (1 + posLog s) = A ^ 2 * (2 * (s - 1) ^ 2 * (1 + posLog s)) := by
    ring
  rw [e2, e3]
  exact mul_le_mul_of_nonneg_left key hA2.le

variable {ι : Type} [Fintype ι]

theorem l2Norm_nonneg (p g : ι → ℝ) : 0 ≤ l2Norm p g := Real.sqrt_nonneg _

theorem l2Norm_sq {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    l2Norm p g ^ 2 = ∑ i, p i * g i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _))

theorem sum_mul_le_l2Norm {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hg : ∀ i, 0 ≤ g i) : ∑ i, p i * g i ≤ l2Norm p g := by
  set m := ∑ i, p i * g i with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hg i)
  have hv : 0 ≤ ∑ i, p i * (g i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have e : ∑ i, p i * (g i - m) ^ 2 = ∑ i, p i * g i ^ 2 - m ^ 2 := by
    have : ∀ i, p i * (g i - m) ^ 2 = p i * g i ^ 2 - 2 * m * (p i * g i) + m ^ 2 * p i :=
      fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hp1, ← hm]
    ring
  rw [← Real.sqrt_sq hm0]
  exact Real.sqrt_le_sqrt (by linarith)

theorem sum_mul_sq_sub_l2Norm {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∑ i, p i * (g i - l2Norm p g) ^ 2 =
      2 * l2Norm p g * (l2Norm p g - ∑ i, p i * g i) := by
  have hA2 := l2Norm_sq (g := g) hp
  set A := l2Norm p g with hA
  have : ∀ i, p i * (g i - A) ^ 2 = p i * g i ^ 2 - 2 * A * (p i * g i) + A ^ 2 * p i :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hp1, ← hA2]
  ring

theorem sum_mul_sq_sub_le_two_mul {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hg : ∀ i, 0 ≤ g i) (c : ℝ) :
    ∑ i, p i * (g i - l2Norm p g) ^ 2 ≤ 2 * ∑ i, p i * (g i - c) ^ 2 := by
  have hA2 := l2Norm_sq (g := g) hp
  have hmA := sum_mul_le_l2Norm hp hp1 hg
  have hm0 : 0 ≤ ∑ i, p i * g i := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hg i)
  rw [sum_mul_sq_sub_l2Norm hp hp1]
  set A := l2Norm p g with hA
  set m := ∑ i, p i * g i with hm
  have e : ∑ i, p i * (g i - c) ^ 2 = A ^ 2 - 2 * c * m + c ^ 2 := by
    have : ∀ i, p i * (g i - c) ^ 2 = p i * g i ^ 2 - 2 * c * (p i * g i) + c ^ 2 * p i :=
      fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hp1, ← hA2]
    ring
  rw [e]
  nlinarith [sq_nonneg (c - m)]

theorem variance_le_sum_mul_sq_sub {p g : ι → ℝ} (_hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (c : ℝ) : variance p g ≤ ∑ i, p i * (g i - c) ^ 2 := by
  unfold variance
  set m := ∑ i, p i * g i with hm
  have e : ∀ d : ℝ, ∑ i, p i * (g i - d) ^ 2 = ∑ i, p i * g i ^ 2 - 2 * d * m + d ^ 2 := by
    intro d
    have : ∀ i, p i * (g i - d) ^ 2 = p i * g i ^ 2 - 2 * d * (p i * g i) + d ^ 2 * p i :=
      fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hp1]
    ring
  rw [e, e]
  nlinarith [sq_nonneg (c - m)]

theorem sum_mul_sq_sub_le_truncatedEnergy (hM : 1 ≤ M) {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∑ i, p i * (g i - l2Norm p g) ^ 2 ≤ truncatedEnergy M p g :=
  Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (sq_sub_le_truncWeight hM _ _) (hp i)

theorem variance_le_truncatedEnergy (hM : 1 ≤ M) {p g : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) : variance p g ≤ truncatedEnergy M p g :=
  (variance_le_sum_mul_sq_sub hp hp1 _).trans (sum_mul_sq_sub_le_truncatedEnergy hM hp)

theorem truncatedEnergy_nonneg (hM : 1 ≤ M) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (g : ι → ℝ) :
    0 ≤ truncatedEnergy M p g :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (truncWeight_nonneg hM _ _)

theorem truncatedEnergy_smul (_hM : 1 ≤ M) {p : ι → ℝ} (_hp : ∀ i, 0 ≤ p i) (g : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    truncatedEnergy M p (fun i => c * g i) = c ^ 2 * truncatedEnergy M p g := by
  unfold truncatedEnergy
  have hl : l2Norm p (fun i => c * g i) = c * l2Norm p g := by
    unfold l2Norm
    have e : ∑ i, p i * (c * g i) ^ 2 = c ^ 2 * ∑ i, p i * g i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rw [hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hc.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp [truncWeight_zero]
  by_cases hA : l2Norm p g = 0
  · rw [hA, mul_zero, truncWeight_zero, truncWeight_zero]
    ring
  · rw [truncWeight_of_ne (mul_ne_zero hpos.ne' hA), truncWeight_of_ne hA,
      mul_div_mul_left _ _ hpos.ne']
    ring

end

end B0167
