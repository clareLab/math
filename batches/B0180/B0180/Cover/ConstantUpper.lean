module

public import B0180.Cover.ConstantBound
public import B0180.Cover.CoverMap
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
public import B0180.Statements.Main

@[expose] public section

open B0041 B0041.Statements

namespace B0180

theorem commuting_correction_constant_upper :
    ∀ d : ℕ, 2 ≤ d → Statements.ValidConstant d (2 ^ (6 * d ^ 6 + 59 * d ^ 5)) := by
  intro d hd n s
  have : NeZero d := ⟨by omega⟩
  obtain ⟨σ, hσ, hle⟩ := upper_bound_grid hd s
  rw [Fintype.card_fin] at hle
  exact ⟨σ, hσ, hle.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (cDGrid_le d hd)))⟩

open B0180.Statements

theorem le_orbitFactor (d : ℕ) :
    d.choose 2 * (2 * c0B d + 1) ^ d ≤ orbitFactor d := by
  have ht := tau_le_two_pow d
  rw [show d ^ 2 + 2 * d + 1 = (d + 1) ^ 2 by ring] at ht
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left ht 1))) 1) d)

theorem cDGrid_le_exp (d : ℕ) (hd : 2 ≤ d) : cDGrid d ≤ 2 ^ errorExponent d := by
  have h2 : (2 : ℕ) ≤ 2 ^ 1 := by decide
  have h4 : (4 : ℕ) ≤ 2 ^ 2 := by decide
  refine le_two_pow_of_le (le_two_pow_mul h4
    (le_two_pow_pow (le_two_pow_mul h2 (cCGrid_le d (by omega))) d)) ?_
  have expand (s a b c e f k : ℕ) :
      (2 + (1 + (s * a + b + c + e + f + 1)) * k) * 2 =
        4 + ((2 * s) * a + 2 * (b + c + e + f + 2)) * k := by ring
  rw [errorExponent, Nat.le_div_iff_mul_le (by decide : 0 < 2), expand,
    two_mul_sumSub d (by omega)]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [show e + 2 - 1 = e + 1 by omega]
  exact le_of_eq (by ring)

theorem cDGrid_two : cDGrid 2 ≤ 2 ^ 1312 := by
  unfold cDGrid cCGrid cBarGrid
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  decide +kernel

theorem commuting_correction_bounds : CommutingCorrectionBounds := by
  refine ⟨cDGrid_le_exp, cDGrid_two, by decide, ?_⟩
  intro d hd X _ s
  let : NeZero d := ⟨by omega⟩
  let : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  obtain ⟨hc, he, ho⟩ := correction_spec hd s
  exact ⟨correction s, hc, he, fun x => ho x⟩

end B0180
