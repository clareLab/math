module

public import B0175.Entropy.MarkerWindows
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace B0175

open Filter Topology

section Digits

variable (b : ℕ) (x : ℝ)

noncomputable def digitRemainder : ℕ → ℝ
  | 0 => x
  | m + 1 => digitRemainder m -
      (min ⌊digitRemainder m * (b : ℝ) ^ (m + 1)⌋₊ (b - 1) : ℕ) / (b : ℝ) ^ (m + 1)

noncomputable def digit (m : ℕ) : ℕ := min ⌊digitRemainder b x m * (b : ℝ) ^ (m + 1)⌋₊ (b - 1)

theorem digitRemainder_succ (m : ℕ) :
    digitRemainder b x (m + 1) = digitRemainder b x m - digit b x m / (b : ℝ) ^ (m + 1) := rfl

theorem digit_le (m : ℕ) : digit b x m ≤ b - 1 := min_le_right _ _

theorem digitRemainder_bounds (hb : 1 ≤ b) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∀ m, 0 ≤ digitRemainder b x m ∧ digitRemainder b x m ≤ 1 / (b : ℝ) ^ m
  | 0 => by
    show 0 ≤ x ∧ x ≤ 1 / (b : ℝ) ^ 0
    rw [pow_zero, div_one]
    exact ⟨h0, h1⟩
  | m + 1 => by
    obtain ⟨hr0, hr1⟩ := digitRemainder_bounds hb h0 h1 m
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
    have hB : (0 : ℝ) < (b : ℝ) ^ (m + 1) := pow_pos hb0 _
    obtain ⟨y, hy⟩ : ∃ y, y = digitRemainder b x m * (b : ℝ) ^ (m + 1) := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by
      rw [hy]
      exact mul_nonneg hr0 hB.le
    have hyb : y ≤ b := by
      have hm : (b : ℝ) ^ m ≠ 0 := (pow_pos hb0 m).ne'
      rw [hy]
      calc digitRemainder b x m * (b : ℝ) ^ (m + 1) ≤ 1 / (b : ℝ) ^ m * (b : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hr1 hB.le
        _ = b := by
          rw [pow_succ]
          field_simp
    have hdig : digit b x m = min ⌊y⌋₊ (b - 1) := by rw [digit, ← hy]
    have hd : (digit b x m : ℝ) ≤ y ∧ y - digit b x m ≤ 1 := by
      have hfl := Nat.floor_le hy0
      have hlt := Nat.lt_floor_add_one y
      rw [hdig]
      rcases le_total ⌊y⌋₊ (b - 1) with h | h
      · rw [min_eq_left h]
        exact ⟨hfl, by linarith⟩
      · rw [min_eq_right h]
        have hc : ((b - 1 : ℕ) : ℝ) = b - 1 := by
          rw [Nat.cast_sub hb, Nat.cast_one]
        have hc' : ((b - 1 : ℕ) : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h
        exact ⟨hc'.trans hfl, by rw [hc]; linarith⟩
    rw [digitRemainder_succ]
    constructor
    · rw [sub_nonneg, div_le_iff₀ hB, ← hy]
      exact hd.1
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hB, ← hy]
      linarith [hd.2]

theorem sum_digit : ∀ m, ∑ i ∈ Finset.range m, (digit b x i : ℝ) / (b : ℝ) ^ (i + 1) =
    x - digitRemainder b x m
  | 0 => by simp [digitRemainder]
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_digit m, digitRemainder_succ]
    ring

theorem tendsto_sum_digit (hb : 2 ≤ b) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Tendsto (fun J => ∑ i ∈ Finset.range J, (digit b x i : ℝ) / (b : ℝ) ^ (i + 1)) atTop
      (𝓝 x) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hlim : Tendsto (fun m => 1 / (b : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb1)
  have hr : Tendsto (digitRemainder b x) atTop (𝓝 0) :=
    squeeze_zero (fun m => (digitRemainder_bounds b x (by omega) h0 h1 m).1)
      (fun m => (digitRemainder_bounds b x (by omega) h0 h1 m).2) hlim
  have h := (tendsto_const_nhds (x := x)).sub hr
  rw [sub_zero] at h
  exact h.congr fun J => (sum_digit b x J).symm

end Digits

section ClippedParts

noncomputable def clippedPart (y : ℝ) (i : ℕ) : ℝ := min 1 (max 0 (y - i))

theorem clippedPart_nonneg (y : ℝ) (i : ℕ) : 0 ≤ clippedPart y i :=
  le_min zero_le_one (le_max_left _ _)

theorem clippedPart_le_one (y : ℝ) (i : ℕ) : clippedPart y i ≤ 1 := min_le_left _ _

theorem sum_clippedPart (y : ℝ) :
    ∀ s : ℕ, ∑ i ∈ Finset.range s, clippedPart y i = min (s : ℝ) (max 0 y)
  | 0 => by
    rw [Finset.sum_range_zero, Nat.cast_zero, min_eq_left (le_max_left _ _)]
  | s + 1 => by
    rw [Finset.sum_range_succ, sum_clippedPart y s]
    simp only [clippedPart, Nat.cast_add, Nat.cast_one, min_def, max_def]
    split_ifs <;> linarith

end ClippedParts

section Classes

variable {p : ℕ} [Fact p.Prime]

theorem sum_classesBelow_digit (d : ℕ → ℕ) (hd : ∀ m, d m ≤ p ^ 2 - 1) (f : ℕ → ℝ) (J : ℕ) :
    ∑ κ ∈ classesBelow (p := p) J,
      (if (κ : ℕ × ℕ).2 ≤ d (κ : ℕ × ℕ).1 then f (κ : ℕ × ℕ).1 else 0) =
        ∑ m ∈ Finset.range J, (d m : ℝ) * f m := by
  classical
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [classesBelow, Finset.sum_subtype_eq_sum_filter
    (fun q : ℕ × ℕ => if q.2 ≤ d q.1 then f q.1 else 0), Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  have e : ∀ l ∈ Finset.range (p ^ 2), (if 0 < l ∧ l < p ^ 2 then
      (if l ≤ d m then f m else 0) else 0) = if l ∈ Finset.Icc 1 (d m) then f m else 0 := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    by_cases h1 : 0 < l ∧ l < p ^ 2
    · rw [ite_eq_left h1]
      by_cases h2 : l ≤ d m
      · rw [ite_eq_left h2, ite_eq_left (Finset.mem_Icc.2 ⟨h1.1, h2⟩)]
      · rw [ite_eq_right h2, ite_eq_right fun h => h2 (Finset.mem_Icc.1 h).2]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 ⟨(Finset.mem_Icc.1 h).1, hl'⟩]
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
  have e2 : (Finset.range (p ^ 2)).filter (fun l => l ∈ Finset.Icc 1 (d m)) =
      Finset.Icc 1 (d m) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    have := hd m
    omega
  rw [e2, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]

theorem tendsto_sum_partDigits (c₀ y : ℝ) (s : ℕ) (hy0 : 0 ≤ y) (hys : y ≤ s) :
    Tendsto (fun J => ∑ i : Fin s, ∑ κ ∈ classesBelow (p := p) J,
      (if (κ : ℕ × ℕ).2 ≤ digit (p ^ 2) (clippedPart y i) (κ : ℕ × ℕ).1 then c₀ else 0) /
        ((p : ℝ) ^ 2) ^ ((κ : ℕ × ℕ).1 + 1)) atTop (𝓝 (c₀ * y)) := by
  have hp2 : 2 ≤ p ^ 2 := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow two_ne_zero p)
  have hpart : ∀ i : Fin s, Tendsto (fun J => ∑ κ ∈ classesBelow (p := p) J,
      (if (κ : ℕ × ℕ).2 ≤ digit (p ^ 2) (clippedPart y i) (κ : ℕ × ℕ).1 then c₀ else 0) /
        ((p : ℝ) ^ 2) ^ ((κ : ℕ × ℕ).1 + 1)) atTop (𝓝 (c₀ * clippedPart y i)) := by
    intro i
    have h := (tendsto_sum_digit (p ^ 2) (clippedPart y i) hp2 (clippedPart_nonneg y i)
      (clippedPart_le_one y i)).const_mul c₀
    refine h.congr fun J => ?_
    have e := sum_classesBelow_digit (p := p) (digit (p ^ 2) (clippedPart y i))
      (fun m => digit_le _ _ m) (fun m => c₀ / ((p : ℝ) ^ 2) ^ (m + 1)) J
    beta_reduce at e
    simp only [ite_div, zero_div]
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin s)) fun i _ => hpart i
  have e : ∑ i : Fin s, c₀ * clippedPart y i = c₀ * y := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => clippedPart y i),
      sum_clippedPart, max_eq_right hy0, min_eq_right hys]
  rwa [e] at h

end Classes

end B0175
