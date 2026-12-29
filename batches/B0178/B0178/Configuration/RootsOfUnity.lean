module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace B0178

variable {K : Type} [Field K]

theorem ne_zero_of_pow_eq_one {l : ℕ} (hl : l ≠ 0) {t : K} (ht : t ^ l = 1) : t ≠ 0 := by
  rintro rfl
  rw [zero_pow hl] at ht
  exact zero_ne_one ht

theorem eq_of_pow_eq_pow_of_pow_eq_one {l e : ℕ} (hl : l.Prime) (he : e ≠ 0) (hel : e < l)
    {t s : K} (ht : t ^ l = 1) (hs : s ^ l = 1) (h : t ^ e = s ^ e) : t = s := by
  have hs0 := ne_zero_of_pow_eq_one hl.ne_zero hs
  have hu1 : (t / s) ^ l = 1 := by rw [div_pow, ht, hs, div_one]
  have hue : (t / s) ^ e = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hs0)]
  have hcop : Nat.gcd e l = 1 := Nat.Coprime.symm (Nat.coprime_of_lt_prime he hel hl)
  have hg : (t / s) ^ Nat.gcd e l = 1 := pow_gcd_eq_one.2 ⟨hue, hu1⟩
  rw [hcop, pow_one] at hg
  exact (div_eq_one_iff_eq hs0).1 hg

theorem eq_one_of_pow_eq_one_of_pow_eq_one {l e : ℕ} (hl : l.Prime) (he : e ≠ 0) (hel : e < l)
    {u : K} (hu : u ^ l = 1) (hue : u ^ e = 1) : u = 1 :=
  eq_of_pow_eq_pow_of_pow_eq_one hl he hel hu (one_pow l) (by rw [hue, one_pow])

theorem trinomial_ratio {a : ℕ} {c d t t' : K} (ht0 : t ≠ 0) (hta : t ^ a + c * t + d = 0)
    (hta' : t' ^ a + c * t' + d = 0) :
    c * (t' / t - (t' / t) ^ a) * t = d * ((t' / t) ^ a - 1) := by
  have ht' : t' = t' / t * t := (div_mul_cancel₀ t' ht0).symm
  set u := t' / t
  rw [ht', mul_pow] at hta'
  linear_combination (-(u ^ a)) * hta + hta'

theorem card_mul_card_sub_one_le_of_trinomial {l a : ℕ} (hl : l.Prime) (ha : 0 < a)
    (hal : a < l) {c d : K} (hd : d ≠ 0) (S U : Finset K)
    (hS : ∀ t ∈ S, t ^ l = 1 ∧ t ^ a + c * t + d = 0)
    (hU : ∀ u : K, u ^ l = 1 → u ≠ 1 → u ∈ U) : S.card * (S.card - 1) ≤ U.card := by
  have hcard : S.card * (S.card - 1) = S.offDiag.card := by
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  rw [hcard]
  have hratio : ∀ q ∈ S.offDiag, (q.2 / q.1) ^ l = 1 ∧ q.2 / q.1 ≠ 1 ∧
      c * (q.2 / q.1 - (q.2 / q.1) ^ a) * q.1 = d * ((q.2 / q.1) ^ a - 1) ∧
      (q.2 / q.1) ^ a ≠ 1 := by
    intro q hq
    rw [Finset.mem_offDiag] at hq
    obtain ⟨h1, h2, hne⟩ := hq
    have h10 := ne_zero_of_pow_eq_one hl.ne_zero (hS _ h1).1
    have hl1 : (q.2 / q.1) ^ l = 1 := by rw [div_pow, (hS _ h1).1, (hS _ h2).1, div_one]
    have hne1 : q.2 / q.1 ≠ 1 := fun h => hne ((div_eq_one_iff_eq h10).1 h).symm
    refine ⟨hl1, hne1, trinomial_ratio h10 (hS _ h1).2 (hS _ h2).2, fun h => hne1 ?_⟩
    exact eq_one_of_pow_eq_one_of_pow_eq_one hl ha.ne' hal hl1 h
  refine Finset.card_le_card_of_injOn (fun q => q.2 / q.1) ?_ ?_
  · intro q hq
    exact hU _ (hratio q hq).1 (hratio q hq).2.1
  · intro q hq r hr hqr
    replace hq : q ∈ S.offDiag := hq
    replace hr : r ∈ S.offDiag := hr
    have hqr' : q.2 / q.1 = r.2 / r.1 := hqr
    obtain ⟨-, -, hq3, hq4⟩ := hratio q hq
    obtain ⟨-, -, hr3, -⟩ := hratio r hr
    rw [← hqr'] at hr3
    have hrhs : d * ((q.2 / q.1) ^ a - 1) ≠ 0 := mul_ne_zero hd (sub_ne_zero.2 hq4)
    have hcoef : c * (q.2 / q.1 - (q.2 / q.1) ^ a) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq3
      exact hrhs hq3.symm
    have h1 : q.1 = r.1 := mul_left_cancel₀ hcoef (hq3.trans hr3.symm)
    rw [Finset.mem_offDiag] at hq hr
    have hq10 := ne_zero_of_pow_eq_one hl.ne_zero (hS _ hq.1).1
    have h2 : q.2 = r.2 := by
      have e1 : q.2 = q.2 / q.1 * q.1 := (div_mul_cancel₀ _ hq10).symm
      have e2 : r.2 = r.2 / r.1 * r.1 :=
        (div_mul_cancel₀ _ (ne_zero_of_pow_eq_one hl.ne_zero (hS _ hr.1).1)).symm
      rw [e1, e2, hqr', h1]
    exact Prod.ext h1 h2

end B0178
