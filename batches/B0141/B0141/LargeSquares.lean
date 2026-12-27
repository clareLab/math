module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset
open scoped Classical
noncomputable section

theorem product_identity (x d c : ℕ) :
    (x^2+c)*((x+d)^2+c) = (x*(x+d)+c)^2 + c*d^2 := by ring

theorem square_quotients_ne {x d c a p q : ℕ} (hc : c ≤ 3) (c1 : 1 ≤ c) (d1 : 1 ≤ d)
    (dx : d < x) (hx : x^2+c = a*p^2) (hy : (x+d)^2+c = a*q^2) : False := by
  have e := product_identity x d c
  rw [hx, hy] at e
  set k := x*(x+d)+c
  have m2 : (a*p*q)^2 = k^2 + c*d^2 := by rw [← e]; ring
  have cd : 1 ≤ c*d^2 := Nat.mul_le_mul c1 (Nat.one_le_pow _ _ d1)
  have lt : k^2 < (a*p*q)^2 := by omega
  have kl : k < a*p*q := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp lt
  have sq : (k+1)^2 ≤ (a*p*q)^2 := Nat.pow_le_pow_left kl 2
  have big : 2*k + 1 ≤ c*d^2 := by nlinarith [sq, m2]
  have small : c*d^2 ≤ 4*d^2 := Nat.mul_le_mul_right _ (by omega)
  have four : 4*d^2 ≤ 2*(x*(x+d)) := by nlinarith
  have kk : x*(x+d) ≤ k := Nat.le_add_right _ _
  omega

theorem card_large_square_le (c N Y : ℕ) (hc : c = 1 ∨ c = 3) (hY : 1 ≤ Y) :
    ((Ico N (2*N)).filter fun x => ∃ p : ℕ, Y ≤ p ∧ p^2 ∣ x^2+c).card ≤ 4*N^2/Y^2 := by
  have c3 : c ≤ 3 := by omega
  have c1 : 1 ≤ c := by omega
  let f : ℕ → ℕ := fun x =>
    if h : ∃ p : ℕ, Y ≤ p ∧ p^2 ∣ x^2+c then (x^2+c)/(Classical.choose h)^2 else 0
  have spec (x : ℕ) (h : ∃ p : ℕ, Y ≤ p ∧ p^2 ∣ x^2+c) :
      ∃ p, Y ≤ p ∧ p^2 ∣ x^2+c ∧ f x = (x^2+c)/p^2 :=
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2,
      by simp only [f, dite_eq_left h]⟩
  calc ((Ico N (2*N)).filter fun x => ∃ p : ℕ, Y ≤ p ∧ p^2 ∣ x^2+c).card
      ≤ (Icc 1 (4*N^2/Y^2)).card := by
        refine card_le_card_of_injOn f ?_ ?_
        · intro x hx
          obtain ⟨m, h⟩ := mem_filter.mp hx
          obtain ⟨lo, hi⟩ := mem_Ico.mp m
          obtain ⟨p, hp, dv, e⟩ := spec x h
          have pp : 0 < p^2 := pow_pos (by omega) 2
          have Yp : Y^2 ≤ p^2 := Nat.pow_le_pow_left hp 2
          have pos : 0 < x^2+c := by omega
          have up : x^2+c ≤ 4*N^2 := by nlinarith
          rw [e]
          refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos dv) pp, ?_⟩
          calc (x^2+c)/p^2 ≤ (4*N^2)/p^2 := Nat.div_le_div_right up
            _ ≤ 4*N^2/Y^2 := Nat.div_le_div_left Yp (pow_pos (by omega) 2)
        · intro x hx y hy fxy
          obtain ⟨mx, h1⟩ := mem_filter.mp hx
          obtain ⟨my, h2⟩ := mem_filter.mp hy
          obtain ⟨p, hp, dp, ep⟩ := spec x h1
          obtain ⟨q, hq, dq, eq⟩ := spec y h2
          obtain ⟨lx, ux⟩ := mem_Ico.mp mx
          obtain ⟨ly, uy⟩ := mem_Ico.mp my
          have ex : x^2+c = ((x^2+c)/p^2)*p^2 := (Nat.div_mul_cancel dp).symm
          have ey : y^2+c = ((y^2+c)/q^2)*q^2 := (Nat.div_mul_cancel dq).symm
          rw [ep] at fxy
          rw [eq] at fxy
          rcases Nat.lt_trichotomy x y with o|o|o
          · exfalso
            obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
            rw [← fxy] at ey
            exact square_quotients_ne c3 c1 (by omega) (by omega) ex ey
          · exact o
          · exfalso
            obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
            rw [fxy] at ex
            exact square_quotients_ne c3 c1 (by omega) (by omega) ey ex
    _ = 4*N^2/Y^2 := by simp

end
end B0141
