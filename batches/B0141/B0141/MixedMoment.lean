module

public import B0141.DyadicLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter
open scoped Classical
noncomputable section

variable {b K N p q z : ℕ} {C : ℝ}

theorem crt_card (hp : 0 < p) (hq : 0 < q) (cop : p.Coprime q) {S T : Finset ℕ}
    (hS : S ⊆ range p) (hT : T ⊆ range q) :
    ((range (p*q)).filter fun r => r%p ∈ S ∧ r%q ∈ T).card = S.card*T.card := by
  rw [← card_product]
  apply le_antisymm
  · refine card_le_card_of_injOn (fun r => (r%p, r%q)) ?_ ?_
    · intro r hr
      exact mem_product.mpr (mem_filter.mp hr).2
    intro r hr s hs eq
    obtain ⟨a, b⟩ := Prod.mk.inj eq
    have same : r ≡ s [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨a, b⟩
    exact same.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hr).1)
      (mem_range.mp (mem_filter.mp hs).1)
  have hCrtResidues (st : ℕ × ℕ) (h : st ∈ S ×ˢ T) :
      (Nat.chineseRemainder cop st.1 st.2 : ℕ) % p = st.1 ∧
        (Nat.chineseRemainder cop st.1 st.2 : ℕ) % q = st.2 := by
    obtain ⟨s, t⟩ := mem_product.mp h
    have c := (Nat.chineseRemainder cop st.1 st.2).2
    exact ⟨Eq.trans c.1 (Nat.mod_eq_of_lt (mem_range.mp (hS s))),
      Eq.trans c.2 (Nat.mod_eq_of_lt (mem_range.mp (hT t)))⟩
  refine card_le_card_of_injOn (fun st => (Nat.chineseRemainder cop st.1 st.2 : ℕ)) ?_ ?_
  · intro st hst
    obtain ⟨u, v⟩ := hCrtResidues st hst
    obtain ⟨s, t⟩ := mem_product.mp hst
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul cop _ _ hp.ne' hq.ne'), ?_⟩
    simp only [u, v]
    exact ⟨s, t⟩
  intro st hst uv huv eq
  obtain ⟨a, b⟩ := hCrtResidues st hst
  obtain ⟨c, d⟩ := hCrtResidues uv huv
  have same : (Nat.chineseRemainder cop st.1 st.2 : ℕ) = Nat.chineseRemainder cop uv.1 uv.2 := eq
  rw [same] at a b
  exact Prod.ext (a.symm.trans c) (b.symm.trans d)

theorem jointResidueOffsets_eq_residueOffsets (N : ℕ) (hp : 0 < p) (hq : 0 < q) (S T : Finset ℕ) :
    jointResidueOffsets N p q S T =
      residueOffsets N (p*q) ((range (p*q)).filter fun r => r%p ∈ S ∧ r%q ∈ T) := by
  ext i
  simp only [jointResidueOffsets, residueOffsets, mem_filter, mem_range,
      Nat.mod_mod_of_dvd i (dvd_mul_right p q),
    Nat.mod_mod_of_dvd i (dvd_mul_left q p), Nat.mod_lt i (by positivity : 0 < p*q), true_and]

theorem jointResidueOffsets_card_ge (N : ℕ) (hp : 0 < p) (hq : 0 < q) (cop : p.Coprime q)
    {S T : Finset ℕ} (hS : S ⊆ range p) (hT : T ⊆ range q) :
    (S.card*T.card:ℝ)*((N:ℝ)/(p*q) - 1) ≤ (jointResidueOffsets N p q S T).card := by
  have ge := residueOffsets_card_ge N (by positivity : 0 < p*q)
    (filter_subset (fun r => r%p ∈ S ∧ r%q ∈ T) (range (p*q)))
  rw [← jointResidueOffsets_eq_residueOffsets N hp hq, crt_card hp hq cop hS hT] at ge
  push_cast at ge
  linarith only [ge]

theorem weight_le_two (hb : b = 1 ∨ b = 3) (N : ℕ) (big : 3 ≤ K) (pr : p.Prime) :
    weight b K N p ≤ 2 := by
  have m := (shiftedRoots_card_le hb N big pr).trans (rootWeight_le_two b p)
  have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
  have lg := Real.log_le_sub_one_of_pos pp
  have nn := Real.log_natCast_nonneg p
  unfold weight
  rw [div_le_iff₀ pp]
  nlinarith only [m, lg, nn, Nat.cast_nonneg (α:=ℝ) (shiftedRoots b K N p).card]

theorem sum_primeLogTerm_mul_ge (N : ℕ) (big : 3 ≤ K) (pr : p.Prime) (qr : q.Prime) :
    N*weight 1 K N p*weight 3 K N q - 4*Real.log p*Real.log q -
      (if q = p then 2*N*weight 1 K N p else 0) ≤
    ∑ i ∈ range N, primeLogTerm 1 K N p i * primeLogTerm 3 K N q i := by
  have u := Real.log_natCast_nonneg p
  have v := Real.log_natCast_nonneg q
  have nn : 0 ≤ ∑ i ∈ range N, primeLogTerm 1 K N p i * primeLogTerm 3 K N q i :=
    sum_nonneg fun i _ => mul_nonneg (by unfold primeLogTerm; split <;> positivity)
      (by unfold primeLogTerm; split <;> positivity)
  by_cases same : q = p
  · subst q
    rw [ite_eq_left rfl]
    have w3 := weight_le_two (Or.inr rfl) N big pr
    have w1 := weight_nonneg 1 K N p
    nlinarith only [w3, w1, nn, mul_nonneg u u, Nat.cast_nonneg (α:=ℝ) N,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) w1]
  rw [ite_eq_right same, sub_zero]
  have eq : (∑ i ∈ range N, primeLogTerm 1 K N p i * primeLogTerm 3 K N q i) =
      (jointResidueOffsets N p q (shiftedRoots 1 K N p) (shiftedRoots 3 K N q)).card*
        (Real.log p*Real.log q) := by
    rw [jointResidueOffsets, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i%p ∈ shiftedRoots 1 K N p <;> by_cases k : i%q ∈ shiftedRoots 3 K N q <;>
      simp [h, k, primeLogTerm]
  rw [eq]
  have ge := mul_le_mul_of_nonneg_right (jointResidueOffsets_card_ge N pr.pos qr.pos
    ((Nat.coprime_primes pr qr).mpr (Ne.symm same)) (shiftedRoots_subset 1 K N p)
    (shiftedRoots_subset 3 K N q)) (mul_nonneg u v)
  have a := (shiftedRoots_card_le (Or.inl rfl) N big pr).trans (rootWeight_le_two 1 p)
  have bq := (shiftedRoots_card_le (Or.inr rfl) N big qr).trans (rootWeight_le_two 3 q)
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul a bq (Nat.cast_nonneg _) (by norm_num))
    (mul_nonneg u v)
  have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
  have pq : (0:ℝ) < q := by exact_mod_cast qr.pos
  have id : (N:ℝ)*weight 1 K N p*weight 3 K N q =
      ((shiftedRoots 1 K N p).card*(shiftedRoots 3 K N q).card:ℝ)*((N:ℝ)/(p*q))*
        (Real.log p*Real.log q) := by
    unfold weight
    ring
  linarith only [ge, hi, id]

theorem mixed_moment (N : ℕ) (big : 3 ≤ K) (bound : ∀ X : ℕ, theta (fun _ => 1) X ≤ C*X)
    (fit : z^2 ≤ N) :
    N*primeSum (weight 1 K N) z*primeSum (weight 3 K N) z - 4*C^2*N -
        2*N*primeSum (weight 1 K N) z ≤
      ∑ i ∈ range N, smallSum 1 K N z i * smallSum 3 K N z i := by
  have eq : ∑ i ∈ range N, smallSum 1 K N z i * smallSum 3 K N z i =
      ∑ p ∈ primesLE z, ∑ q ∈ primesLE z,
        ∑ i ∈ range N, primeLogTerm 1 K N p i * primeLogTerm 3 K N q i := by
    simp only [smallSum, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq]
  refine le_trans ?_ (sum_le_sum (s:=primesLE z) fun p hp => sum_le_sum (s:=primesLE z)
    fun q hq => sum_primeLogTerm_mul_ge N big (prime_of_mem_primesLE hp) (prime_of_mem_primesLE hq))
  have same (p : ℕ) (hp : p ∈ primesLE z) :
      ∑ q ∈ primesLE z, (if q = p then 2*N*weight 1 K N p else 0) = 2*N*weight 1 K N p := by
    rw [sum_ite_eq', ite_eq_left hp]
  simp only [sum_sub_distrib]
  rw [sum_congr rfl same]
  have low := sum_nonneg (s:=primesLE z) fun p _ => Real.log_natCast_nonneg p
  have cap : ∑ p ∈ primesLE z, Real.log p ≤ C*z := by
    simpa only [theta, one_mul] using bound z
  have sqb := pow_le_pow_left₀ low cap 2
  rw [mul_pow] at sqb
  have le : (z:ℝ)^2 ≤ N := by exact_mod_cast fit
  have e1 : ∑ p ∈ primesLE z, ∑ q ∈ primesLE z, (N:ℝ)*weight 1 K N p*weight 3 K N q =
      N*primeSum (weight 1 K N) z*primeSum (weight 3 K N) z := by
    rw [primeSum, primeSum, mul_assoc, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have e2 : ∑ p ∈ primesLE z, ∑ q ∈ primesLE z, 4*Real.log p*Real.log q =
      4*(∑ p ∈ primesLE z, Real.log p)^2 := by
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have e3 : ∑ p ∈ primesLE z, 2*(N:ℝ)*weight 1 K N p = 2*N*primeSum (weight 1 K N) z := by
    rw [primeSum, mul_sum]
  rw [e1, e2, e3]
  nlinarith only [sqb, le, sq_nonneg C]

end
end B0141
