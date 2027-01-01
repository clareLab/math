module

public import B0184.Ratios.Interpolation

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios



theorem numerical_bound {a b s d n x y u : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hs : 0 ≤ s) (hd : 0 < d) (hn : 0 < n)
    (h : 8 * n * s ≤ d ^ 3) (hx : x ^ 4 ≤ n ^ 4 * (2 * (1 - a ^ 2)) ^ 3)
    (hy : y ^ 4 ≤ n ^ 4 * (2 * (1 - b ^ 2)) ^ 3) (hu : |u| ^ 3 ≤ s * x ^ 2 * y ^ 2) :
    u ≤ n * d * (1 - a * b) := by
  have ha' : 0 ≤ 1 - a ^ 2 := sub_nonneg.mpr (pow_le_one₀ ha.1 ha.2)
  have hb' : 0 ≤ 1 - b ^ 2 := sub_nonneg.mpr (pow_le_one₀ hb.1 hb.2)
  have hab : 0 ≤ 1 - a * b :=
    sub_nonneg.mpr ((mul_le_of_le_one_left hb.1 ha.2).trans hb.2)
  have hh : (1 - a ^ 2) * (1 - b ^ 2) ≤ (1 - a * b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  apply le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) (by positivity)
  calc
    u ^ 6 = (|u| ^ 3) ^ 2 := by rw [← pow_mul, Even.pow_abs (by decide : Even (3 * 2))]
    _ ≤ (s * x ^ 2 * y ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hu _
    _ = s ^ 2 * (x ^ 4 * y ^ 4) := by ring
    _ ≤ s ^ 2 * ((n ^ 4 * (2 * (1 - a ^ 2)) ^ 3) * (n ^ 4 * (2 * (1 - b ^ 2)) ^ 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hx hy (by positivity) (by positivity)) (by positivity)
    _ = n ^ 6 * (8 * n * s) ^ 2 * ((1 - a ^ 2) * (1 - b ^ 2)) ^ 3 := by ring
    _ ≤ n ^ 6 * (d ^ 3) ^ 2 * ((1 - a * b) ^ 2) ^ 3 := by gcongr
    _ = _ := by ring

theorem form_centered [Nonempty A] {D : A → A → ℝ} {d : ℝ}
    (hr : ∀ i, ∑ j, D i j = d) (hc : ∀ j, ∑ i, D i j = d)
    (f g : A → ℝ) :
    form (centered D d) (deviation f) (deviation g) =
      form D f g - Fintype.card A * d * mean f * mean g := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e1 : ∀ i, ∑ j, centered D d i j = 0 := by
    intro i
    rw [show (fun j => centered D d i j) = (fun j => D i j - d / Fintype.card A) from rfl,
      sum_sub_distrib, hr, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self]
  have e2 : ∀ j, ∑ i, centered D d i j = 0 := by
    intro j
    simp only [centered, sum_sub_distrib, hc, sum_const, card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hn, sub_self]
  have e3 : ∀ (u : A → ℝ), form (centered D d) u (deviation g) = form (centered D d) u g := by
    intro u
    simp only [form, deviation, mul_sub, sum_sub_distrib, ← sum_mul, e1, zero_mul,
      sub_zero]
  rw [e3]
  have e4 : form (centered D d) (deviation f) g = form (centered D d) f g := by
    simp only [form, deviation, mul_sub, sub_mul, sum_sub_distrib]
    rw [sum_comm (f := fun i j => centered D d i j * mean f * g j)]
    simp only [← sum_mul, e2, zero_mul, sum_const_zero, sub_zero]
  rw [e4]
  simp only [form, centered, sub_mul, sum_sub_distrib, ← mul_sum, ← sum_mul, mean]
  field_simp

end Ratios

end B0184
