module

public import B0198.RamifiedCharacters.Defs
public import B0198.Arithmetic.Valuations
import Mathlib.RingTheory.Coprime.Lemmas

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField WithZero

theorem ramification_divisibility : Statements.RamificationDivisibility := by
  intro K E _ _ _ _ _ p w hover n hn a h e
  obtain ⟨z, hz⟩ := h
  have nz : z ≠ 0 := by
    intro he
    exact (map_ne_zero (algebraMap K E)).mpr a.ne_zero (by rw [← hz, he, zero_pow hn.ne'])
  let b := Units.mk0 z nz
  have hv := p.valuation_liesOver E w (K := K) a.val
  change p.valuation K a.val ^ e = w.valuation E (algebraMap K E a.val) at hv
  have hpow : b.val ^ n = algebraMap K E a.val := hz
  rw [← hpow, map_pow, ord_valuation, ord_valuation, ← exp_nsmul, ← exp_nsmul,
    exp_inj, Int.nsmul_eq_mul, Int.nsmul_eq_mul, mul_neg, mul_neg, neg_inj] at hv
  have hd : (n : ℤ) ∣ e * ord p a := ⟨ord w b, hv⟩
  exact ⟨hd, fun h => h.isCoprime.dvd_of_dvd_mul_left hd⟩

end B0198.RamifiedCharacters
