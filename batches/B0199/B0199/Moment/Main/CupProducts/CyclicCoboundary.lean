module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0199.Moment.CupProducts

open Finset

variable {p : ℕ}

def partialSum (E : ℕ → ZMod p) (k : ℕ) : ZMod p := -∑ t ∈ range k, E t

theorem partialSum_zero (E : ℕ → ZMod p) : partialSum E 0 = 0 := by
  simp [partialSum]

theorem partialSum_succ (E : ℕ → ZMod p) (k : ℕ) :
    partialSum E (k + 1) = partialSum E k - E k := by
  rw [partialSum, partialSum, sum_range_succ]
  ring

theorem sum_range_mul_of_periodic {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ)
    (hf : ∀ t, f (t + n) = f t) (j : ℕ) :
    ∑ t ∈ range (n * j), f t = j • ∑ t ∈ range n, f t := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hshift : ∀ c t, f (c * n + t) = f t := by
      intro c
      induction c with
      | zero => intro t; simp
      | succ c ihc =>
        intro t
        rw [show (c + 1) * n + t = (c * n + t) + n by ring, hf, ihc]
    rw [show n * (j + 1) = n * j + n by ring, sum_range_add, ih, succ_nsmul]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [show n * j + t = j * n + t by ring, hshift]

theorem partialSum_periodic (E : ℕ → ZMod p) (n : ℕ) (hE : ∀ t, E (t + n) = E t) (k c : ℕ) :
    partialSum E (k + c * (n * p)) = partialSum E k := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show k + (c + 1) * (n * p) = (k + c * (n * p)) + n * p by ring]
    rw [← ih, partialSum, partialSum, sum_range_add]
    have hper : ∀ t, E (k + c * (n * p) + (t + n)) = E (k + c * (n * p) + t) := by
      intro t
      rw [← add_assoc, hE]
    rw [sum_range_mul_of_periodic (fun t => E (k + c * (n * p) + t)) n hper p]
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem cyclic_coboundary (E : ℕ → ℕ → ZMod p) (K : ℕ → ZMod p) (h0 : ∀ i, E i 0 = 0)
    (hcoc : ∀ i j, E i (j + 1) = E i j + E (i + j) 1 - K i * E j 1) (i j : ℕ) :
    E i j = partialSum (fun t => E t 1) i + K i * partialSum (fun t => E t 1) j -
      partialSum (fun t => E t 1) (i + j) := by
  induction j with
  | zero => rw [h0, partialSum_zero, add_zero]; ring
  | succ j ih =>
    rw [hcoc, ih, ← add_assoc, partialSum_succ, partialSum_succ]
    ring

theorem dvd_of_ordCompl (hp : p.Prime) {n k : ℕ} (hn : n ≠ 0) (h1 : n ∣ k)
    (h2 : p ^ (n.factorization p + 1) ∣ k) : n * p ∣ k := by
  have hc : Nat.Coprime (n / p ^ n.factorization p) (p ^ (n.factorization p + 1)) :=
    (Nat.coprime_ordCompl hp hn).symm.pow_right _
  have hm : n / p ^ n.factorization p ∣ k := (Nat.ordCompl_dvd n p).trans h1
  have e : n * p = n / p ^ n.factorization p * p ^ (n.factorization p + 1) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
    ring
  rw [e]
  exact hc.mul_dvd_of_dvd_of_dvd hm h2

theorem prime_power_period (hp : p.Prime) {q : ℕ} (hq : 1 < q) (hcop : Nat.Coprime q p)
    (s : ℕ) : ∃ e : ℕ, ∀ k : ℕ, q ^ k ≡ 1 [MOD p ^ e] → p ^ s ∣ k := by
  obtain ⟨a, ha⟩ : ∃ a, a = q ^ (p - 1) := ⟨_, rfl⟩
  have ha1 : 1 < a := by
    rw [ha]
    exact one_lt_pow₀ hq (by have := hp.two_le; omega)
  refine ⟨a ^ (p ^ s) + 1, fun k hk => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = p ^ (a ^ (p ^ s) + 1) := ⟨_, rfl⟩
  rw [← hN] at hk
  have hEuler : q ^ Nat.totient N ≡ 1 [MOD N] := by
    rw [hN]
    exact Nat.ModEq.pow_totient (hcop.pow_right _)
  have cvt (j : ℕ) : a ^ j ≡ 1 [MOD N] ↔ orderOf (a : ZMod N) ∣ j := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, orderOf_dvd_iff_pow_eq_one]
  have htot : a ^ (p ^ (a ^ (p ^ s))) ≡ 1 [MOD N] := by
    have e : Nat.totient N = p ^ (a ^ (p ^ s)) * (p - 1) := by
      rw [hN, Nat.totient_prime_pow_succ hp]
    rw [e] at hEuler
    have hpow : ∀ j, a ^ j = q ^ (j * (p - 1)) := fun j => by rw [ha, ← pow_mul, mul_comm]
    rw [hpow]
    exact hEuler
  obtain ⟨t, _, et⟩ := (Nat.dvd_prime_pow hp).mp ((cvt _).mp htot)
  have ht : s ≤ t := by
    by_contra! h
    have e : a ^ (p ^ t) ≡ 1 [MOD N] := (cvt (p ^ t)).mpr (by rw [et])
    have hm : 1 < a ^ (p ^ t) := one_lt_pow₀ ha1 (pow_pos hp.pos t).ne'
    have lt : a ^ (p ^ t) < N := by
      rw [hN]
      calc a ^ (p ^ t) ≤ a ^ (p ^ s) :=
            Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hp.pos h.le)
        _ < a ^ (p ^ s) + 1 := Nat.lt_succ_self _
        _ < 2 ^ (a ^ (p ^ s) + 1) := Nat.lt_two_pow_self
        _ ≤ p ^ (a ^ (p ^ s) + 1) := Nat.pow_le_pow_left hp.two_le _
    change a ^ (p ^ t) % N = 1 % N at e
    rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (hm.trans lt)] at e
    exact hm.ne' e
  have hak : a ^ k ≡ 1 [MOD N] := by
    have h := hk.pow (p - 1)
    rw [one_pow, ← pow_mul, mul_comm, pow_mul, ← ha] at h
    exact h
  exact dvd_trans (by rw [et]; exact pow_dvd_pow _ ht) ((cvt k).mp hak)

end B0199.Moment.CupProducts
