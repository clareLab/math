module

public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Selberg.MainFinish

theorem one_char_apply (x : ZMod PrimChar.one.q) : PrimChar.one.χ x = 1 := by
  have : Subsingleton (ZMod PrimChar.one.q) := show Subsingleton (ZMod 1) from inferInstance
  exact MulChar.one_apply (isUnit_of_subsingleton x)

theorem charGaussSum_one : charGaussSum PrimChar.one = 1 := by
  unfold charGaussSum
  change ∑ a ∈ range 1, _ = (1 : ℂ)
  rw [range_one, sum_singleton, one_char_apply]
  simp

theorem parity_one : parity PrimChar.one = 0 := by
  unfold parity
  rw [ite_eq_left (one_char_apply _)]

theorem twistRoot_one_even (d L : ℕ) :
    Even ((∑ j ∈ Icc 1 (d / 2), weightK d L j) + d % 2 * twistE d PrimChar.one) := by
  have h1 : (∑ j ∈ Icc 1 (d / 2), weightK d L j) =
      (∑ j ∈ Icc 1 (d / 2), (2 * L + 2 * j)) + (d / 2) * (d % 2) := by
    rw [show (d / 2) * (d % 2) = ∑ j ∈ Icc 1 (d / 2), d % 2 by simp, ← sum_add_distrib]
    rfl
  have h2 : Even (∑ j ∈ Icc 1 (d / 2), (2 * L + 2 * j)) :=
    Finset.even_sum _ fun j _ => ⟨L + j, by ring⟩
  rw [h1, twistE, parity_one, add_zero]
  obtain ⟨m, hm⟩ := h2
  rw [hm]
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · rw [h]; exact ⟨m, by ring⟩
  · rw [h]
    rcases Nat.mod_two_eq_zero_or_one (d / 2) with h' | h'
    · rw [h']; exact ⟨m + (d / 2) / 2, by omega⟩
    · rw [h']; exact ⟨m + (d / 2) / 2 + 1, by omega⟩

theorem twistRoot_one_conj (d L : ℕ) :
    conj (twistRoot d L PrimChar.one) = twistRoot d L PrimChar.one := by
  obtain ⟨m, hm⟩ := twistRoot_one_even d L
  have hq : ((PrimChar.one.q : ℝ)) = 1 := by simp [PrimChar.one]
  rw [twistRoot, charGaussSum_one, hq, Real.sqrt_one, Complex.ofReal_one, div_one, one_pow,
    mul_one, hm]
  have hI : Complex.I ^ (-((m + m : ℕ) : ℤ)) = ((-1 : ℂ) ^ m)⁻¹ := by
    rw [zpow_neg, zpow_natCast, ← two_mul, pow_mul, Complex.I_sq]
  rw [hI]
  simp

end Selberg.MainFinish
