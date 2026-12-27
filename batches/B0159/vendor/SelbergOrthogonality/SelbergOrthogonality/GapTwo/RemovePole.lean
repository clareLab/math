module

public import SelbergOrthogonality.GapTwo.Defs
public import SelbergOrthogonality.Factorization.UFD

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Selberg.GapTwo

def binomialCoeff (c : ℂ) : Coeff :=
  ⟨fun n => if n = 1 then 1 else if n = 2 then c else 0, by simp⟩

def binomialValue (c s : ℂ) : ℂ := 1 + c * (2 : ℂ) ^ (-s)

theorem binomial_series (c s : ℂ) :
    LSeriesHasSum (binomialCoeff c) s (binomialValue c s) := by
  have hz : ∀ n : ℕ, n ∉ ({1, 2} : Finset ℕ) → LSeries.term (binomialCoeff c) s n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    by_cases h0 : n = 0
    · simp [h0]
    rw [LSeries.term_of_ne_zero h0]
    change (if n = 1 then 1 else if n = 2 then c else (0 : ℂ)) / _ = 0
    simp [hn.1, hn.2]
  have hs : HasSum (LSeries.term (binomialCoeff c) s)
      (∑ n ∈ ({1, 2} : Finset ℕ), LSeries.term (binomialCoeff c) s n) :=
    hasSum_sum_of_ne_finset_zero hz
  have he : ∑ n ∈ ({1, 2} : Finset ℕ), LSeries.term (binomialCoeff c) s n = binomialValue c s := by
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), LSeries.term_of_ne_zero one_ne_zero,
      LSeries.term_of_ne_zero (by decide : (2 : ℕ) ≠ 0)]
    change (1 : ℂ) / ((1 : ℕ) : ℂ) ^ s + c / ((2 : ℕ) : ℂ) ^ s = _
    simp [binomialValue, Complex.cpow_neg, div_eq_mul_inv]
  rw [he] at hs
  exact hs

theorem binomial_growth (c : ℂ) : QuadraticGrowth (binomialValue c) := by
  have h : QuadraticGrowth fun z : ℂ => (2 : ℂ) ^ (-z) := by
    simpa using cpow_neg_growth (q := 2) (by norm_num)
  exact qg_add (qg_const 1) ((qg_const c).mul h)

def cancelArch : Archimedean := { unitArch with Q := 2, hQ := by norm_num }

def cancelValue (s : ℂ) := binomialValue (-1) s * binomialValue (-2) s

theorem cancel_completed (s : ℂ) :
    cancelArch.factor s * cancelValue s = (2 : ℂ) ^ s + (2 : ℂ) ^ (1 - s) - 3 := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have he : cancelArch.factor s = (2 : ℂ) ^ s := by
    have : IsEmpty (Fin cancelArch.r) := by unfold cancelArch unitArch; infer_instance
    rw [Archimedean.factor, Finset.prod_of_isEmpty, mul_one]
    norm_num [cancelArch]
  rw [he, cancelValue, binomialValue, binomialValue, Complex.cpow_sub _ _ h2,
    Complex.cpow_one, Complex.cpow_neg]
  have h : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl h2)
  field_simp
  ring

theorem cancel_continuation :
    Continuation (binomialCoeff (-1) * binomialCoeff (-2)) cancelArch 0 cancelValue where
  entire := by
    have hd : Differentiable ℂ fun z : ℂ => (2 : ℂ) ^ (-z) :=
      differentiable_id.neg.const_cpow (Or.inl (by norm_num))
    exact ((differentiable_const _).add (hd.const_mul (-1))).mul
      ((differentiable_const _).add (hd.const_mul (-2)))
  order := ((binomial_growth (-1)).mul (binomial_growth (-2))).finiteOrder
  series s _ := by
    rw [pow_zero, div_one]
    exact ArithmeticFunction.LSeriesHasSum_mul (binomial_series _ s) (binomial_series _ s)
  equation s _ _ := by
    have h : ∀ z : ℂ, conj ((2 : ℂ) ^ z) = (2 : ℂ) ^ conj z := fun z => by
      simpa using (ofReal_cpow_conj (x := 2) (by norm_num) z).symm
    rw [pow_zero, div_one, pow_zero, div_one, cancel_completed, cancel_completed]
    change _ = 1 * _
    simp only [one_mul, map_sub, map_add, map_ofNat, h, map_one, conj_conj, sub_sub_cancel]
    ring

theorem exists_entire {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (ha : a 1 = 1) :
    ∃ b B G, Continuation b B 0 G ∧ b 1 = 1 ∧ B.degree = A.degree := by
  induction m generalizing a A g with
  | zero => exact ⟨a, A, g, h, ha, rfl⟩
  | succ m ih =>
    have hz : (fun s => g s * cancelValue s) 1 = 0 := by
      norm_num [cancelValue, binomialValue, Complex.cpow_neg]
    have hn : (a * (binomialCoeff (-1) * binomialCoeff (-2))) 1 = 1 := by
      rw [ArithmeticFunction.mul_apply_one, ArithmeticFunction.mul_apply_one, ha]
      change (1 : ℂ) * (1 * 1) = 1
      simp
    obtain ⟨b, B, G, hb, hb1, hB⟩ := ih (Continuation.lower (h.mul cancel_continuation) hz) hn
    refine ⟨b, B, G, hb, hb1, ?_⟩
    have : IsEmpty (Fin cancelArch.r) := by unfold cancelArch unitArch; infer_instance
    have hd : cancelArch.degree = 0 := by
      rw [Archimedean.degree, Finset.sum_of_isEmpty, mul_zero]
    rw [hB, Archimedean.join_degree, hd, add_zero]

end Selberg.GapTwo
