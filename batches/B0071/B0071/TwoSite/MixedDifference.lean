module

public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0071

noncomputable def mixedDifference (c t₁ t₂ d₁ d₂ : ℝ) : ℝ :=
  max c (max (t₁ + d₁) (t₂ + d₂)) - max c (max (t₁ + d₁) t₂) - max c (max t₁ (t₂ + d₂)) +
    max c (max t₁ t₂)

theorem abs_max_max_add_sub_le (c x y d : ℝ) :
    |max c (max (x + d) y) - max c (max x y)| ≤ |d| := by
  have hA := abs_max_sub_max_le_max (x + d) y x y
  rw [add_sub_cancel_left, sub_self, abs_zero, max_eq_left (abs_nonneg d)] at hA
  have hB := abs_max_sub_max_le_max c (max (x + d) y) c (max x y)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (max (x + d) y - max x y))] at hB
  exact hB.trans hA

theorem max_max_add_sub_bounds (c x y d : ℝ) :
    min 0 d ≤ max c (max (x + d) y) - max c (max x y) ∧
      max c (max (x + d) y) - max c (max x y) ≤ max 0 d := by
  have h := abs_le.1 (abs_max_max_add_sub_le c x y d)
  rcases le_total 0 d with hd | hd
  · have hmono : max c (max x y) ≤ max c (max (x + d) y) :=
      max_le_max le_rfl (max_le_max (by linarith) le_rfl)
    rw [min_eq_left hd, max_eq_right hd]
    rw [abs_of_nonneg hd] at h
    exact ⟨by linarith, h.2⟩
  · have hmono : max c (max (x + d) y) ≤ max c (max x y) :=
      max_le_max le_rfl (max_le_max (by linarith) le_rfl)
    rw [min_eq_right hd, max_eq_left hd]
    rw [abs_of_nonpos hd] at h
    exact ⟨by linarith, by linarith⟩

theorem abs_mixedDifference_le (c t₁ t₂ d₁ d₂ : ℝ) : |mixedDifference c t₁ t₂ d₁ d₂| ≤ |d₁| := by
  obtain ⟨h1, h2⟩ := max_max_add_sub_bounds c t₁ (t₂ + d₂) d₁
  obtain ⟨h3, h4⟩ := max_max_add_sub_bounds c t₁ t₂ d₁
  have e : mixedDifference c t₁ t₂ d₁ d₂ =
      (max c (max (t₁ + d₁) (t₂ + d₂)) - max c (max t₁ (t₂ + d₂))) -
        (max c (max (t₁ + d₁) t₂) - max c (max t₁ t₂)) := by
    unfold mixedDifference
    ring
  rw [e, abs_le]
  rcases le_total 0 d₁ with hd | hd
  · have hm1 : min 0 d₁ = 0 := min_eq_left hd
    have hm2 : max 0 d₁ = d₁ := max_eq_right hd
    rw [abs_of_nonneg hd]
    constructor <;> linarith
  · have hm1 : min 0 d₁ = d₁ := min_eq_right hd
    have hm2 : max 0 d₁ = 0 := max_eq_left hd
    rw [abs_of_nonpos hd]
    constructor <;> linarith

theorem max_sub_max_antitone {q y w w' : ℝ} (hqy : q ≤ y) (hw : w ≤ w') :
    max w' y - max w' q ≤ max w y - max w q := by
  simp only [max_def]
  split_ifs <;> linarith

theorem mixedDifference_nonneg {c t₁ t₂ d₁ d₂ : ℝ} (h : 0 ≤ d₁ ∧ d₂ ≤ 0 ∨ d₁ ≤ 0 ∧ 0 ≤ d₂) :
    0 ≤ mixedDifference c t₁ t₂ d₁ d₂ := by
  unfold mixedDifference
  simp only [← max_assoc c]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := max_sub_max_antitone (q := t₂ + d₂) (y := t₂) (w := max c t₁)
      (w' := max c (t₁ + d₁)) (by linarith) (max_le_max le_rfl (by linarith))
    linarith
  · have := max_sub_max_antitone (q := t₂) (y := t₂ + d₂) (w := max c (t₁ + d₁))
      (w' := max c t₁) (by linarith) (max_le_max le_rfl (by linarith))
    linarith

theorem mixedDifference_eq {c t₁ t₂ d₁ d₂ : ℝ} (hc : c ≤ t₁) (h₁ : t₁ < t₂)
    (h₂ : t₂ - t₁ < d₁) (h₃ : t₂ - t₁ < -d₂) : mixedDifference c t₁ t₂ d₁ d₂ = t₂ - t₁ := by
  unfold mixedDifference
  rw [max_eq_left (by linarith : t₂ + d₂ ≤ t₁ + d₁), max_eq_left (by linarith : t₂ ≤ t₁ + d₁),
    max_eq_right (by linarith : c ≤ t₁ + d₁), max_eq_left (by linarith : t₂ + d₂ ≤ t₁),
    max_eq_right hc, max_eq_right h₁.le, max_eq_right (by linarith : c ≤ t₂)]
  ring

end B0071
