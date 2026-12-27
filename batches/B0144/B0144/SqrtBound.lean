module

public import B0144.HalfArcs
public import Mathlib.Analysis.Real.Sqrt

@[expose] public noncomputable section

open Finset

namespace B0144

open Statements

variable {ℓ : ℕ} [NeZero ℓ]

theorem shiftCost_eq_zero_of_eq_one (hℓ : ℓ = 1) (A B : ZMod ℓ → ZMod ℓ → ℝ)
    (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) (x y : ZMod ℓ) :
    shiftCost A B x y = 0 := by
  have : Subsingleton (ZMod ℓ) := ZMod.subsingleton_iff.mpr hℓ
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rw [Subsingleton.elim (i + x) i, Subsingleton.elim (j + y) i, Subsingleton.elim j i,
    hA.2.2, hB.2.2, sub_self, abs_zero]

theorem shiftCost_nonneg (A B : ZMod ℓ → ZMod ℓ → ℝ) (x y : ZMod ℓ) : 0 ≤ shiftCost A B x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem meanShiftCost_nonneg (A B : ZMod ℓ → ZMod ℓ → ℝ) : 0 ≤ meanShiftCost A B := by
  unfold meanShiftCost
  have := shiftCost_nonneg A B 0 0
  have := shiftCost_nonneg A B 1 1
  linarith

theorem cycleBound_sqrt (L : ℕ) (hℓL : ℓ ≤ L) (A B : ZMod ℓ → ZMod ℓ → ℝ)
    (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) :
    CycleBound (2 - 2 / (1 + Real.sqrt (6 * L)))
      ((Real.sqrt (6 * L) - 1) / (2 * (1 + Real.sqrt (6 * L)))) A B := by
  set s := Real.sqrt (6 * L) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 6 * L := Real.sq_sqrt (by positivity)
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hℓ1.trans hℓL
  have hs1 : 1 ≤ s := by nlinarith
  have hpos : 0 < 1 + s := by linarith
  have hk : (2 - 2 / (1 + s)) / 2 = s / (1 + s) := by
    field_simp
    ring
  unfold CycleBound
  rw [hk]
  have h10 := shiftCost_one_zero (A := A) (B := B) hA.2.1 hB.2.1
  set X := meanShiftCost A B with hX
  set Y := shiftCost A B 0 1 with hY
  have hX0 : 0 ≤ X := meanShiftCost_nonneg A B
  have hY0 : 0 ≤ Y := shiftCost_nonneg A B 0 1
  by_cases hcase : X ≤ s * Y
  · refine ⟨0, fun _ => true, le_rfl, div_nonneg (by linarith) (by positivity), zero_le_one, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith
  · push Not at hcase
    have hXpos : 0 < X := lt_of_le_of_lt (by positivity) hcase
    have hle := meanShiftCost_le A B hA hB
    rw [← hX, h10, ← hY] at hle
    have hYpos : 0 < Y := by
      by_contra hY'
      have : Y = 0 := le_antisymm (not_lt.mp hY') hY0
      rw [this] at hle
      simp at hle
      linarith
    have hℓ2 : 2 ≤ ℓ := by
      by_contra h
      have h1 : ℓ = 1 := by omega
      have := shiftCost_eq_zero_of_eq_one h1 A B hA hB 0 1
      rw [← hY] at this
      linarith
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hℓ2.trans hℓL
    have hs3 : 3 < s := by nlinarith
    have hY2 : 0 < shiftCost A B 0 1 + shiftCost A B 1 0 := by rw [h10, ← hY]; linarith
    obtain ⟨ζ, hζ⟩ := exists_arc_gap A B hA hB hℓ2 hY2
    rw [h10, ← hY, ← hX] at hζ
    set W := meanRotationCost A B ζ
    have hℓr : (0 : ℝ) < ℓ := by positivity
    have hℓs : 6 * (ℓ : ℝ) ≤ s ^ 2 := by
      rw [hs2]
      exact_mod_cast Nat.mul_le_mul_left 6 hℓL
    set q := X ^ 2 / (ℓ * (Y + Y)) with hqdef
    have hq : q * (ℓ * (2 * Y)) = X ^ 2 := by
      rw [hqdef, show Y + Y = 2 * Y by ring]
      exact div_mul_cancel₀ _ (by positivity)
    have hu : s * Y ≤ X := hcase.le
    have hu0 : 0 ≤ s * Y := by positivity
    have p1 : 2 * s * X * (s * Y) ≤ 2 * s * X * X :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    have p2 : (s * Y) * (s * Y) ≤ X * X := mul_self_le_mul_self hu0 hu
    have p3 : (s - 3) * ((s * Y) * (s * Y)) ≤ (s - 3) * (X * X) :=
      mul_le_mul_of_nonneg_left p2 (by linarith)
    have e1 : s ^ 2 * Y * (2 * X + (s - 3) * Y) ≤ 3 * (s - 1) * X ^ 2 := by linarith
    have hP : 0 ≤ 2 * X + (s - 3) * Y := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ s - 3) hY0
      linarith
    have hq' : (s - 1) * q * (ℓ * (2 * Y)) = (s - 1) * X ^ 2 := by rw [mul_assoc, hq]
    have e2 : 6 * (ℓ : ℝ) * (Y * (2 * X + (s - 3) * Y)) ≤ s ^ 2 * (Y * (2 * X + (s - 3) * Y)) :=
      mul_le_mul_of_nonneg_right hℓs (mul_nonneg hY0 hP)
    have e3 : 2 * X + (s - 3) * Y ≤ (s - 1) * q := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc (show 0 < ℓ * (2 * Y) by positivity)
      linarith
    set β := (s - 1) / (2 * (1 + s)) with hβ
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by positivity)
    have hβ1 : β ≤ 1 := by
      rw [hβ, div_le_one (by positivity)]
      linarith
    refine ⟨β, ζ, hβ0, le_rfl, hβ1, ?_⟩
    have hW : β * W ≤ β * (X - q + 3 / 2 * (Y + Y)) := mul_le_mul_of_nonneg_left hζ hβ0
    have key : s / (1 + s) * (X + Y) - (X - β * q + 3 * β * Y) =
        ((s - 1) * q - (2 * X + (s - 3) * Y)) / (2 * (1 + s)) := by
      rw [hβ]
      have : 1 + s ≠ 0 := hpos.ne'
      field_simp
      ring
    have hkey : 0 ≤ ((s - 1) * q - (2 * X + (s - 3) * Y)) / (2 * (1 + s)) :=
      div_nonneg (by linarith) (by positivity)
    linarith

theorem sqrtCycleLengthBound : SqrtCycleLengthBound := by
  intro V W _ _ _ G H _ _ σ τ L hL
  have hs0 : 0 ≤ Real.sqrt (6 * L) := Real.sqrt_nonneg _
  refine deltaEd_le_of_cycleBound G H σ τ _
    (fun _ => (Real.sqrt (6 * L) - 1) / (2 * (1 + Real.sqrt (6 * L)))) L hL
    (fun ℓ _ hℓ A B hA hB => cycleBound_sqrt L hℓ A B hA hB) (fun v v' _ _ => le_of_eq ?_)
  have : 1 + Real.sqrt (6 * L) ≠ 0 := by positivity
  field_simp
  ring

end B0144
