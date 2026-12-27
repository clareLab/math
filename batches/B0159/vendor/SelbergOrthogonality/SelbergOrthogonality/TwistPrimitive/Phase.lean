module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

open Set Finset

namespace Selberg.Explicit

variable {Φ Φ' : ℝ → ℝ}

theorem phase_mvt (hd : ∀ t, HasDerivAt Φ (Φ' t) t) (a b : ℝ) :
    ∃ ξ, min a b ≤ ξ ∧ ξ ≤ max a b ∧ Φ b - Φ a = Φ' ξ * (b - a) := by
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope Φ Φ' h
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    refine ⟨ξ, by rw [min_eq_left h.le]; exact hξ.1.le, by rw [max_eq_right h.le]; exact hξ.2.le, ?_⟩
    rw [he]
    field_simp [sub_ne_zero.2 h.ne']
  · subst h
    exact ⟨a, min_le_left _ _, le_max_left _ _, by simp⟩
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope Φ Φ' h
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    refine ⟨ξ, by rw [min_eq_right h.le]; exact hξ.1.le, by rw [max_eq_left h.le]; exact hξ.2.le, ?_⟩
    rw [he]
    field_simp [sub_ne_zero.2 h.ne']
    ring

theorem phase_bounds (hd : ∀ t, HasDerivAt Φ (Φ' t) t) {a b lo hi : ℝ} (hab : a ≤ b)
    (hlo : ∀ t ∈ Icc a b, lo ≤ Φ' t) (hhi : ∀ t ∈ Icc a b, Φ' t ≤ hi) :
    lo * (b - a) ≤ Φ b - Φ a ∧ Φ b - Φ a ≤ hi * (b - a) := by
  obtain ⟨ξ, h1, h2, he⟩ := phase_mvt hd a b
  rw [min_eq_left hab] at h1
  rw [max_eq_right hab] at h2
  rw [he]
  have hba : 0 ≤ b - a := by linarith
  exact ⟨mul_le_mul_of_nonneg_right (hlo ξ ⟨h1, h2⟩) hba,
    mul_le_mul_of_nonneg_right (hhi ξ ⟨h1, h2⟩) hba⟩

theorem count_le {γ : ℤ → ℝ} {c₀ : ℝ} (hph : ∀ n : ℤ, Φ (γ n) = c₀ + n * Real.pi)
    (hmono : Monotone Φ) (I : Finset ℤ) {u v : ℝ} (huv : u ≤ v) :
    ((I.filter fun n => γ n ∈ Icc u v).card : ℝ) ≤ (Φ v - Φ u) / Real.pi + 1 := by
  have hpi := Real.pi_pos
  set α := (Φ u - c₀) / Real.pi
  set β := (Φ v - c₀) / Real.pi
  have hsub : (I.filter fun n => γ n ∈ Icc u v) ⊆ Finset.Icc ⌈α⌉ ⌊β⌋ := by
    intro n hn
    rw [Finset.mem_filter] at hn
    have h1 := hmono hn.2.1
    have h2 := hmono hn.2.2
    rw [hph] at h1 h2
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    constructor
    · rw [div_le_iff₀ hpi]
      linarith
    · rw [le_div_iff₀ hpi]
      linarith
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have hc' : ((I.filter fun n => γ n ∈ Icc u v).card : ℝ) ≤ ((⌊β⌋ + 1 - ⌈α⌉).toNat : ℝ) := by
    exact_mod_cast hc
  refine hc'.trans ?_
  have e : (((⌊β⌋ + 1 - ⌈α⌉).toNat : ℤ) : ℝ) = max ((⌊β⌋ + 1 - ⌈α⌉ : ℤ) : ℝ) 0 := by
    rw [Int.toNat_eq_max]
    push_cast
    rfl
  rw [show (((⌊β⌋ + 1 - ⌈α⌉).toNat : ℕ) : ℝ) = (((⌊β⌋ + 1 - ⌈α⌉).toNat : ℤ) : ℝ) by
    norm_cast, e]
  have hαβ : α ≤ β := by
    have := hmono huv
    exact div_le_div_of_nonneg_right (by linarith) hpi.le
  have hf : (⌊β⌋ : ℝ) ≤ β := Int.floor_le β
  have hcl : α ≤ (⌈α⌉ : ℝ) := Int.le_ceil α
  have e2 : (Φ v - Φ u) / Real.pi + 1 = β - α + 1 := by
    simp only [α, β]
    field_simp
    ring
  rw [e2]
  refine max_le ?_ (by linarith)
  push_cast
  linarith

end Selberg.Explicit
