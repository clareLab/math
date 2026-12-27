module

public import B0144.SqrtBound

@[expose] public noncomputable section

open Finset

namespace B0144

open Statements

variable {ℓ : ℕ} [NeZero ℓ]

def CycleCondition (c : ℝ) (A B : ZMod ℓ → ZMod ℓ → ℝ) : Prop :=
  2 * meanShiftCost A B ≤ c * (meanShiftCost A B + shiftCost A B 0 1) ∨
    ∃ ζ : ZMod ℓ → Bool, (3 - c) * meanShiftCost A B + (c - 1) * meanRotationCost A B ζ ≤
      c * (meanShiftCost A B + shiftCost A B 0 1)

def SeparatedCycleCondition (c : ℝ) (A B : ZMod ℓ → ZMod ℓ → ℝ) : Prop :=
  2 * meanShiftCost A B ≤ c * (meanShiftCost A B + shiftCost A B 0 1) ∨
    ∃ ζ : ZMod ℓ → Bool, 2 * (2 - c) * meanShiftCost A B + 2 * (c - 1) * meanRotationCost A B ζ ≤
      c * (meanShiftCost A B + shiftCost A B 0 1)

theorem meanShiftCost_add_nonneg (A B : ZMod ℓ → ZMod ℓ → ℝ) :
    0 ≤ meanShiftCost A B + shiftCost A B 0 1 := by
  have := meanShiftCost_nonneg A B
  have := shiftCost_nonneg A B 0 1
  linarith

theorem CycleCondition.mono {c c' : ℝ} {A B : ZMod ℓ → ZMod ℓ → ℝ} (h : CycleCondition c A B)
    (hc : 1 ≤ c) (hcc : c ≤ c') : CycleCondition c' A B := by
  have hS := meanShiftCost_add_nonneg A B
  rcases h with h | ⟨ζ, h⟩
  · left
    have := mul_le_mul_of_nonneg_right hcc hS
    linarith
  · by_cases hD : 0 ≤ 2 * meanShiftCost A B + shiftCost A B 0 1 - meanRotationCost A B ζ
    · right
      refine ⟨ζ, ?_⟩
      have := mul_le_mul_of_nonneg_right hcc hD
      linarith
    · left
      push Not at hD
      have h1 := mul_le_mul_of_nonpos_right hc hD.le
      have h2 := mul_le_mul_of_nonneg_right (hc.trans hcc) hS
      linarith

theorem SeparatedCycleCondition.mono {c c' : ℝ} {A B : ZMod ℓ → ZMod ℓ → ℝ}
    (h : SeparatedCycleCondition c A B) (hc : 1 ≤ c) (hcc : c ≤ c') :
    SeparatedCycleCondition c' A B := by
  have hS := meanShiftCost_add_nonneg A B
  rcases h with h | ⟨ζ, h⟩
  · left
    have := mul_le_mul_of_nonneg_right hcc hS
    linarith
  · by_cases hD : 0 ≤ 3 * meanShiftCost A B + shiftCost A B 0 1 - 2 * meanRotationCost A B ζ
    · right
      refine ⟨ζ, ?_⟩
      have := mul_le_mul_of_nonneg_right hcc hD
      linarith
    · left
      push Not at hD
      have h1 := mul_le_mul_of_nonpos_right hc hD.le
      have h2 := mul_le_mul_of_nonneg_right (hc.trans hcc) hS
      linarith

theorem cycleBound_of_shift {c b : ℝ} {A B : ZMod ℓ → ZMod ℓ → ℝ} (hb : 0 ≤ b)
    (h : 2 * meanShiftCost A B ≤ c * (meanShiftCost A B + shiftCost A B 0 1)) :
    CycleBound c b A B :=
  ⟨0, fun _ => true, le_rfl, hb, zero_le_one, by linarith⟩

theorem cycleBound_of_cycleCondition {c : ℝ} {A B : ZMod ℓ → ZMod ℓ → ℝ} (hc1 : 1 ≤ c)
    (hc3 : c ≤ 3) (h : CycleCondition c A B) : CycleBound c ((c - 1) / 2) A B := by
  rcases h with h | ⟨ζ, h⟩
  · exact cycleBound_of_shift (by linarith) h
  · exact ⟨(c - 1) / 2, ζ, by linarith, le_rfl, by linarith, by linarith⟩

theorem cycleBound_of_separatedCycleCondition {c : ℝ} {A B : ZMod ℓ → ZMod ℓ → ℝ}
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (h : SeparatedCycleCondition c A B) :
    CycleBound c (c - 1) A B := by
  rcases h with h | ⟨ζ, h⟩
  · exact cycleBound_of_shift (by linarith) h
  · exact ⟨c - 1, ζ, by linarith, le_rfl, by linarith, by linarith⟩

end B0144
