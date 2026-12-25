module

public import B0114.Statements.Main
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0114

open Finset

def signValue (a : ℤˣ) : ℝ := ((a : ℤ) : ℝ)

theorem signValue_mul (a b : ℤˣ) : signValue (a * b) = signValue a * signValue b := by
  simp [signValue, Units.val_mul]

theorem signValue_mul_self (a : ℤˣ) : signValue a * signValue a = 1 := by
  rw [← signValue_mul, Int.units_mul_self]
  simp [signValue]

theorem signValue_neg (a : ℤˣ) : signValue (-a) = -signValue a := by
  simp [signValue]

theorem neg_one_pow_val_add : ∀ x y : ZMod 2,
    ((-1 : ℤˣ) ^ (x + y).val) = (-1) ^ x.val * (-1) ^ y.val := by
  decide

noncomputable def bitSign (x : ZMod 2) : ℝ := signValue ((-1) ^ x.val)

theorem bitSign_add (x y : ZMod 2) : bitSign (x + y) = bitSign x * bitSign y := by
  rw [bitSign, neg_one_pow_val_add, signValue_mul]
  rfl

theorem bitSign_zero : bitSign 0 = 1 := by
  simp [bitSign, signValue]

theorem bitSign_one : bitSign 1 = -1 := by
  show signValue ((-1) ^ 1) = -1
  simp [signValue]

theorem bitSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [bitSign_zero]
  | cons a s ha ih => rw [sum_cons, prod_cons, bitSign_add, ih]

theorem sum_zmod_two (f : ZMod 2 → ℝ) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem sum_bitSign_mul (b : ZMod 2) : ∑ a : ZMod 2, bitSign (a * b) = if b = 0 then 2 else 0 := by
  rw [sum_zmod_two, zero_mul, one_mul, bitSign_zero]
  have hb : b = 0 ∨ b = 1 := by
    revert b
    decide
  rcases hb with rfl | rfl
  · rw [bitSign_zero, ite_eq_left rfl]
    norm_num
  · rw [bitSign_one, ite_eq_right (by decide)]
    norm_num

noncomputable def character {h : ℕ} (r s : Fin h → ZMod 2) : ℝ :=
  signValue (innerProductSign h r s)

theorem character_eq_bitSign {h : ℕ} (r s : Fin h → ZMod 2) :
    character r s = bitSign (r ⬝ᵥ s) := rfl

theorem character_mul_self {h : ℕ} (r s : Fin h → ZMod 2) : character r s * character r s = 1 :=
  signValue_mul_self _

theorem character_mul_character {h : ℕ} (r s s' : Fin h → ZMod 2) :
    character r s * character r s' = character r (s + s') := by
  rw [character_eq_bitSign, character_eq_bitSign, character_eq_bitSign, dotProduct_add,
    bitSign_add]

theorem sum_character {h : ℕ} (t : Fin h → ZMod 2) :
    ∑ r : Fin h → ZMod 2, character r t = if t = 0 then 2 ^ h else 0 := by
  have h1 : ∀ r : Fin h → ZMod 2, character r t = ∏ i, bitSign (r i * t i) := fun r => by
    rw [character_eq_bitSign, dotProduct, bitSign_sum]
  simp_rw [h1]
  have hps : ∑ r : Fin h → ZMod 2, ∏ i, bitSign (r i * t i) =
      ∏ i, ∑ y : ZMod 2, bitSign (y * t i) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [hps]
  simp_rw [sum_bitSign_mul]
  by_cases ht : t = 0
  · subst ht
    simp
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact ht (funext hc)
    rw [ite_eq_right ht]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem sum_character_mul_character {h : ℕ} (s s' : Fin h → ZMod 2) :
    ∑ r : Fin h → ZMod 2, character r s * character r s' = if s = s' then 2 ^ h else 0 := by
  simp_rw [character_mul_character]
  rw [sum_character]
  have hiff : s + s' = 0 ↔ s = s' := by
    constructor
    · intro hs
      funext i
      have := congrFun hs i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      have hx : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      exact hx _ _ this
    · rintro rfl
      funext i
      simp only [Pi.add_apply, Pi.zero_apply]
      have hx : ∀ x : ZMod 2, x + x = 0 := by decide
      exact hx _
  by_cases hs : s = s'
  · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
  · rw [ite_eq_right (fun h0 => hs (hiff.mp h0)), ite_eq_right hs]

theorem sum_sq_character_mul {h : ℕ} (y : (Fin h → ZMod 2) → ℝ) :
    ∑ r, (∑ s, character r s * y s) ^ 2 = 2 ^ h * ∑ s, y s ^ 2 := by
  have hexp : ∀ r, (∑ s, character r s * y s) ^ 2 =
      ∑ s, ∑ s', (character r s * character r s') * (y s * y s') := by
    intro r
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring
  calc ∑ r, (∑ s, character r s * y s) ^ 2 =
        ∑ r, ∑ s, ∑ s', (character r s * character r s') * (y s * y s') :=
        Finset.sum_congr rfl fun r _ => hexp r
    _ = ∑ s, ∑ s', ∑ r, (character r s * character r s') * (y s * y s') := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s, ∑ s', (if s = s' then (2 : ℝ) ^ h else 0) * (y s * y s') := by
        simp_rw [← Finset.sum_mul, sum_character_mul_character]
    _ = 2 ^ h * ∑ s, y s ^ 2 := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.mul_sum, sq]

theorem two_mul_le_sqrt_mul {N X Y T : ℝ} (hN : 0 ≤ N) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hT : T ^ 2 ≤ X * (N * Y)) : 2 * T ≤ Real.sqrt N * (X + Y) := by
  have hB : 0 ≤ Real.sqrt N * (X + Y) := by positivity
  by_cases h2 : 2 * T ≤ 0
  · linarith
  · push Not at h2
    have hsq : (2 * T) ^ 2 ≤ (Real.sqrt N * (X + Y)) ^ 2 := by
      rw [mul_pow (Real.sqrt N) (X + Y), Real.sq_sqrt hN]
      nlinarith [sq_nonneg (X - Y), mul_nonneg hN (sq_nonneg (X - Y))]
    exact (pow_le_pow_iff_left₀ h2.le hB two_ne_zero).mp hsq

theorem sum_sq_add_sum_sq_le {h : ℕ} (q : (Fin h → ZMod 2) → (Fin h → ZMod 2) → ℝ) :
    ∑ r, (∑ s, q r s) ^ 2 + ∑ s, (∑ r, character r s * q r s) ^ 2 ≤
      (2 ^ h + Real.sqrt (2 ^ h)) * ∑ r, ∑ s, q r s ^ 2 := by
  have hN0 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hcard : (Fintype.card (Fin h → ZMod 2) : ℝ) = 2 ^ h := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  obtain ⟨x, hx⟩ : ∃ x : (Fin h → ZMod 2) → ℝ, ∀ r, x r = ∑ s, q r s := ⟨_, fun r => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : (Fin h → ZMod 2) → ℝ, ∀ s, y s = ∑ r, character r s * q r s :=
    ⟨_, fun s => rfl⟩
  simp only [← hx, ← hy]
  have hX0 : 0 ≤ ∑ r, x r ^ 2 := by positivity
  have hY0 : 0 ≤ ∑ s, y s ^ 2 := by positivity
  have hQ0 : 0 ≤ ∑ r, ∑ s, q r s ^ 2 := by positivity
  have h1 : ∑ r, x r ^ 2 + ∑ s, y s ^ 2 =
      ∑ r, ∑ s, (x r + character r s * y s) * q r s := by
    have hxx : ∑ r, ∑ s, x r * q r s = ∑ r, x r ^ 2 :=
      Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum, ← hx, sq]
    have hyy : ∑ r, ∑ s, character r s * y s * q r s = ∑ s, y s ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : ∑ r, character r s * y s * q r s = y s * ∑ r, character r s * q r s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hs, ← hy s, sq]
    simp only [add_mul, Finset.sum_add_distrib, hxx, hyy]
  have hT := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x fun r => ∑ s, character r s * y s
  rw [sum_sq_character_mul] at hT
  have h3 := two_mul_le_sqrt_mul hN0 hX0 hY0 hT
  have h2 : ∑ r, ∑ s, (x r + character r s * y s) ^ 2 = 2 ^ h * ∑ r, x r ^ 2 +
      2 ^ h * ∑ s, y s ^ 2 + 2 * ∑ r, x r * ∑ s, character r s * y s := by
    have hterm : ∀ r s, (x r + character r s * y s) ^ 2 =
        x r ^ 2 + y s ^ 2 + 2 * (x r * (character r s * y s)) := by
      intro r s
      have := character_mul_self r s
      linear_combination (y s ^ 2) * this
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard, ← Finset.mul_sum]
  have h4 : (∑ r, x r ^ 2 + ∑ s, y s ^ 2) ^ 2 ≤
      (∑ r, ∑ s, (x r + character r s * y s) ^ 2) * ∑ r, ∑ s, q r s ^ 2 := by
    rw [h1]
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin h → ZMod 2) ×
      (Fin h → ZMod 2))) (fun p => x p.1 + character p.1 p.2 * y p.2) fun p => q p.1 p.2
    simpa only [Fintype.sum_prod_type] using this
  rw [h2] at h4
  have h5 : (∑ r, x r ^ 2 + ∑ s, y s ^ 2) ^ 2 ≤
      ((2 ^ h + Real.sqrt (2 ^ h)) * ∑ r, ∑ s, q r s ^ 2) * (∑ r, x r ^ 2 + ∑ s, y s ^ 2) := by
    refine h4.trans ?_
    have := mul_le_mul_of_nonneg_right (by linarith : 2 ^ h * ∑ r, x r ^ 2 +
      2 ^ h * ∑ s, y s ^ 2 + 2 * ∑ r, x r * ∑ s, character r s * y s ≤
        (2 ^ h + Real.sqrt (2 ^ h)) * (∑ r, x r ^ 2 + ∑ s, y s ^ 2)) hQ0
    linarith
  rcases (add_nonneg hX0 hY0).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · rw [sq] at h5
    exact le_of_mul_le_mul_right h5 hpos

end B0114
