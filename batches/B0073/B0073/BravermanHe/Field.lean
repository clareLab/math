module

public import B0073.Statements.Main
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section

namespace B0073.BravermanHe

theorem exists_sqrt_neg_one : ∃ θ : GaloisField 3 2, θ * θ = -1 := by
  let := Fintype.ofFinite (GaloisField 3 2)
  have h := FiniteField.isSquare_neg_one_iff (F := GaloisField 3 2)
  rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by norm_num)] at h
  obtain ⟨r, hr⟩ := h.2 (by norm_num)
  exact ⟨r, hr.symm⟩

noncomputable def sqrtNegOne : GaloisField 3 2 :=
  exists_sqrt_neg_one.choose

theorem sqrtNegOne_mul_self : sqrtNegOne * sqrtNegOne = -1 :=
  exists_sqrt_neg_one.choose_spec

noncomputable def galoisElement (x : ℕ) : GaloisField 3 2 :=
  ((x % 3 : ℕ) : GaloisField 3 2) + ((x / 3 : ℕ) : GaloisField 3 2) * sqrtNegOne

theorem natCast_three : ((3 : ℕ) : GaloisField 3 2) = 0 :=
  CharP.cast_eq_zero _ 3

theorem natCast_mod_three (n : ℕ) : ((n % 3 : ℕ) : GaloisField 3 2) = n := by
  have h3 : (3 : GaloisField 3 2) = 0 := by exact_mod_cast natCast_three
  conv_rhs => rw [← Nat.mod_add_div n 3]
  push_cast
  rw [h3, zero_mul, add_zero]

theorem galoisElement_add9 (x y : ℕ) :
    galoisElement (add9 x y) = galoisElement x + galoisElement y := by
  have h1 : add9 x y % 3 = (x + y) % 3 := by unfold add9; omega
  have h2 : add9 x y / 3 = (x / 3 + y / 3) % 3 := by unfold add9; omega
  simp only [galoisElement, h1, h2, natCast_mod_three]
  push_cast
  ring

theorem galoisElement_mul9 (x y : ℕ) :
    galoisElement (mul9 x y) = galoisElement x * galoisElement y := by
  have h1 : mul9 x y % 3 = (x * y + 2 * (x / 3) * (y / 3)) % 3 := by
    unfold mul9
    generalize x * y + 2 * (x / 3) * (y / 3) = A
    generalize x * (y / 3) + y * (x / 3) = B
    omega
  have h2 : mul9 x y / 3 = (x * (y / 3) + y * (x / 3)) % 3 := by
    unfold mul9
    generalize x * y + 2 * (x / 3) * (y / 3) = A
    generalize x * (y / 3) + y * (x / 3) = B
    omega
  have h3 : (3 : GaloisField 3 2) = 0 := by exact_mod_cast natCast_three
  simp only [galoisElement, h1, h2, natCast_mod_three]
  push_cast
  linear_combination (-(((x / 3 : ℕ) : GaloisField 3 2) * ((y / 3 : ℕ) : GaloisField 3 2))) *
    sqrtNegOne_mul_self + ((x / 3 : ℕ) : GaloisField 3 2) * ((y / 3 : ℕ) : GaloisField 3 2) * h3

theorem galoisElement_zero : galoisElement 0 = 0 := by
  simp [galoisElement]

theorem galoisElement_one : galoisElement 1 = 1 := by
  simp [galoisElement]

end B0073.BravermanHe
