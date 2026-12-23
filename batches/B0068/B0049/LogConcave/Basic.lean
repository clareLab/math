module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.Group.Indicator

@[expose] public section

namespace B0049

open Real Set

def LogConcaveOn {V : Type*} [AddCommGroup V] [Module ℝ V] (s : Set V) (f : V → ℝ) : Prop :=
  (∀ x ∈ s, 0 ≤ f x) ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ l : ℝ, 0 < l → l < 1 →
    f x ^ l * f y ^ (1 - l) ≤ f (l • x + (1 - l) • y)

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem LogConcaveOn.mul {s : Set V} {f g : V → ℝ} (hf : LogConcaveOn s f)
    (hg : LogConcaveOn s g) : LogConcaveOn s (fun x ↦ f x * g x) := by
  refine ⟨fun x hx ↦ mul_nonneg (hf.1 x hx) (hg.1 x hx), fun x hx y hy l hl0 hl1 ↦ ?_⟩
  rw [Real.mul_rpow (hf.1 x hx) (hg.1 x hx), Real.mul_rpow (hf.1 y hy) (hg.1 y hy)]
  calc f x ^ l * g x ^ l * (f y ^ (1 - l) * g y ^ (1 - l))
      = (f x ^ l * f y ^ (1 - l)) * (g x ^ l * g y ^ (1 - l)) := by ring
    _ ≤ f (l • x + (1 - l) • y) * g (l • x + (1 - l) • y) :=
        mul_le_mul (hf.2 x hx y hy l hl0 hl1) (hg.2 x hx y hy l hl0 hl1)
          (mul_nonneg (rpow_nonneg (hg.1 x hx) _) (rpow_nonneg (hg.1 y hy) _))
          (le_trans (mul_nonneg (rpow_nonneg (hf.1 x hx) _) (rpow_nonneg (hf.1 y hy) _))
            (hf.2 x hx y hy l hl0 hl1))

theorem LogConcaveOn.mono {s t : Set V} {f : V → ℝ} (hf : LogConcaveOn t f) (hst : s ⊆ t) :
    LogConcaveOn s f :=
  ⟨fun x hx ↦ hf.1 x (hst hx), fun x hx y hy ↦ hf.2 x (hst hx) y (hst hy)⟩

theorem logConcaveOn_indicator {s C : Set V} (hC : Convex ℝ C) :
    LogConcaveOn s (C.indicator 1) := by
  refine ⟨fun x _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x, fun x _ y _ l hl0 hl1 ↦ ?_⟩
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ C
    · have hz : l • x + (1 - l) • y ∈ C := hC hx hy hl0.le (by linarith) (by ring)
      simp [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz]
    · rw [indicator_of_notMem hy, zero_rpow (by linarith), mul_zero]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  · rw [indicator_of_notMem hx, zero_rpow hl0.ne', zero_mul]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem logConcaveOn_exp {s : Set V} {ψ : V → ℝ}
    (hψ : ∀ x ∈ s, ∀ y ∈ s, ∀ l : ℝ, 0 < l → l < 1 →
      l * ψ x + (1 - l) * ψ y ≤ ψ (l • x + (1 - l) • y)) :
    LogConcaveOn s (fun x ↦ exp (ψ x)) := by
  refine ⟨fun x _ ↦ (exp_pos _).le, fun x hx y hy l hl0 hl1 ↦ ?_⟩
  rw [← exp_mul, ← exp_mul, ← exp_add]
  apply exp_le_exp.2
  linarith [hψ x hx y hy l hl0 hl1]

theorem LogConcaveOn.comp {s : Set V} {t : Set W} {f : W → ℝ} (hf : LogConcaveOn t f)
    (A : V → W) (hA : ∀ x y : V, ∀ l : ℝ, A (l • x + (1 - l) • y) = l • A x + (1 - l) • A y)
    (hst : MapsTo A s t) : LogConcaveOn s (fun x ↦ f (A x)) := by
  refine ⟨fun x hx ↦ hf.1 _ (hst hx), fun x hx y hy l hl0 hl1 ↦ ?_⟩
  show f (A x) ^ l * f (A y) ^ (1 - l) ≤ f (A (l • x + (1 - l) • y))
  rw [hA]
  exact hf.2 _ (hst hx) _ (hst hy) l hl0 hl1

theorem LogConcaveOn.const_mul {s : Set V} {f : V → ℝ} (hf : LogConcaveOn s f) {c : ℝ}
    (hc : 0 ≤ c) : LogConcaveOn s (fun x ↦ c * f x) := by
  have h : LogConcaveOn s (fun _ ↦ c) := by
    refine ⟨fun _ _ ↦ hc, fun x _ y _ l _ _ ↦ ?_⟩
    rw [← rpow_add' hc (show l + (1 - l) ≠ 0 by norm_num), add_sub_cancel, rpow_one]
  exact h.mul hf

theorem lt_rpow_mul_rpow {r x y l : ℝ} (hr : 0 ≤ r) (hx : r < x) (hy : r < y) (hl0 : 0 < l)
    (hl1 : l < 1) : r < x ^ l * y ^ (1 - l) := by
  have hx0 : 0 < x := lt_of_le_of_lt hr hx
  have hy0 : 0 < y := lt_of_le_of_lt hr hy
  rcases hr.lt_or_eq with hr0 | hr0
  · have hr' : r = r ^ l * r ^ (1 - l) := by
      rw [← rpow_add' hr (show l + (1 - l) ≠ 0 by norm_num), add_sub_cancel, rpow_one]
    rw [hr']
    calc r ^ l * r ^ (1 - l) < x ^ l * r ^ (1 - l) :=
          mul_lt_mul_of_pos_right (rpow_lt_rpow hr hx hl0) (rpow_pos_of_pos hr0 _)
      _ ≤ x ^ l * y ^ (1 - l) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow hr hy.le (by linarith)) (rpow_nonneg hx0.le _)
  · subst hr0
    exact mul_pos (rpow_pos_of_pos hx0 _) (rpow_pos_of_pos hy0 _)

theorem LogConcaveOn.lt_of_lt {s : Set V} {f : V → ℝ} (hf : LogConcaveOn s f) {r : ℝ}
    (hr : 0 ≤ r) {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hfx : r < f x) (hfy : r < f y) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) : r < f (l • x + (1 - l) • y) :=
  lt_of_lt_of_le (lt_rpow_mul_rpow hr hfx hfy hl0 hl1) (hf.2 x hx y hy l hl0 hl1)

theorem LogConcaveOn.convex_superlevel {s : Set V} {f : V → ℝ} (hf : LogConcaveOn s f)
    (hs : Convex ℝ s) {r : ℝ} (hr : 0 ≤ r) : Convex ℝ {x ∈ s | r < f x} := by
  intro x hx y hy a b ha hb hab
  rcases ha.lt_or_eq with ha0 | ha0
  · rcases hb.lt_or_eq with hb0 | hb0
    · have hb' : b = 1 - a := by linarith
      subst hb'
      exact ⟨hs hx.1 hy.1 ha hb hab, hf.lt_of_lt hr hx.1 hy.1 hx.2 hy.2 ha0 (by linarith)⟩
    · subst hb0
      have : a = 1 := by linarith
      subst this
      simpa using hx
  · subst ha0
    have : b = 1 := by linarith
    subst this
    simpa using hy

theorem LogConcaveOn.ordConnected_superlevel {s : Set ℝ} {f : ℝ → ℝ} (hf : LogConcaveOn s f)
    (hs : s.OrdConnected) {r : ℝ} (hr : 0 ≤ r) : OrdConnected {x ∈ s | r < f x} :=
  (hf.convex_superlevel hs.convex hr).ordConnected

end B0049
