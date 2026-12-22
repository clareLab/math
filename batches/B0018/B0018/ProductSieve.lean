module

public import B0018.HarmonicSums
public import B0018.Discrepancy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat
variable {D W H : ℕ} {f : LatticeMap}

def sieveSum (D : ℕ) (x : ℤ) := ∑ d ∈ Icc 1 D, if (d:ℤ) ∣ x then coef D d else 0

def RoughPair (D : ℕ) (z : Pair) := D < z.1.minFac ∧ D < z.2.minFac

def pairWeight (D : ℕ) (f : LatticeMap) (p : Pair) :=
  sieveSum D (f p).1 ^ 2 * sieveSum D (f p).2 ^ 2

def weightedCount (D : ℕ) (f : LatticeMap) (W H : ℕ) := ∑ p ∈ box W H, pairWeight D f p

theorem sieveSum_of_rough {n : ℕ} (pos : 1 ≤ D) (large : D < n.minFac) :
    sieveSum D n = squarefreeHarmonic D := by
  rw [sieveSum, sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, pos⟩)]
  · simp [coef_one]
  intro d hd ne
  obtain ⟨lo, hi⟩ := mem_Icc.mp hd
  exact ite_eq_right fun dv => large.not_ge
    ((minFac_le_of_dvd (by omega : 2 ≤ d) (Int.natCast_dvd_natCast.mp dv)).trans hi)

theorem card_mul_squarefreeHarmonic_le (pos : 1 ≤ D) {S : Finset Pair} (hS : ∀ z ∈ S, RoughPair D z)
    (cover : ∀ z ∈ S, ∃ p ∈ box W H, f p = ((z.1:ℤ), (z.2:ℤ))) :
    S.card * squarefreeHarmonic D ^ 4 ≤ weightedCount D f W H := by
  choose! g inside eq using cover
  have inj : Set.InjOn g ↑S := by
    intro x hx y hy same
    have e := (eq _ hx).symm.trans ((congrArg f same).trans (eq _ hy))
    simpa only [Prod.mk.injEq, Int.natCast_inj, ← Prod.ext_iff] using e
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum_of_injOn g inj (image_subset_iff.mpr inside) ?_
    (fun p _ _ => by unfold pairWeight; positivity)
  intro z hz
  obtain ⟨a, b⟩ := hS z hz
  simp only [pairWeight, eq z hz, sieveSum_of_rough pos a, sieveSum_of_rough pos b]
  exact le_of_eq (by ring)

private theorem square (D : ℕ) (x : ℤ) :
    sieveSum D x ^ 2 = ∑ u ∈ rows D, if (period u : ℤ) ∣ x then value D u else 0 := by
  rw [sq, sieveSum, rows, sum_mul_sum, sum_product]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  simp only [period, value, Int.natCast_dvd, Nat.lcm_dvd_iff]
  by_cases a : d ∣ x.natAbs <;> by_cases b : e ∣ x.natAbs <;> simp [a, b]

theorem expansion (D : ℕ) (f : LatticeMap) (W H : ℕ) :
    weightedCount D f W H = ∑ u ∈ rows D, ∑ v ∈ rows D,
      value D u * value D v * (divisibleCount f (period u) (period v) W H : ℚ) := by
  simp only [weightedCount, pairWeight, square, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [divisibleCount, ← sum_boole, mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [DividesAt]
  by_cases a : (period u : ℤ) ∣ (f p).1 <;>
    by_cases b : (period v : ℤ) ∣ (f p).2 <;> simp [a, b]

private theorem main_term (D W H : ℕ) :
    (W:ℚ)*H * mean D ^ 2 = ∑ u ∈ rows D, ∑ v ∈ rows D,
      value D u * value D v * ((W:ℚ)*H / ((period u:ℚ)*period v)) := by
  rw [mean, sq, sum_mul_sum, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  ring

theorem weightedCount_le (hf : ResidueInjective f) (D W H : ℕ) :
    weightedCount D f W H ≤ (W:ℚ)*H * mean D ^ 2 +
      ((W:ℚ)+H+(D:ℚ)^4) * (D:ℚ)^8 := by
  let R := (W:ℚ)+H+(D:ℚ)^4
  have big : R * (∑ u ∈ rows D, |value D u|)^2 ≤ R * (D:ℚ)^8 := by
    have pos : 0 ≤ R := by unfold R; positivity
    rw [show (D:ℚ)^8 = ((D:ℚ)^4)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (variation D) 2) pos
  refine le_trans ?_ (add_le_add_right big _)
  rw [expansion, main_term, sq, sum_mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro u hu
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  obtain ⟨a, b⟩ := period_bounds hu
  obtain ⟨c, d⟩ := period_bounds hv
  let gap := (divisibleCount f (period u) (period v) W H : ℚ) -
    (W:ℚ)*H / ((period u:ℚ)*period v)
  have bound : |gap| ≤ R := by
    apply (discrepancy hf a c W H).trans
    unfold R
    apply add_le_add_right
    have h : period u * period v ≤ D^4 := (Nat.mul_le_mul b d).trans_eq (by ring)
    exact_mod_cast h
  have side := (le_abs_self (value D u * value D v * gap)).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left bound (abs_nonneg _)))
  rw [abs_mul] at side
  unfold gap at side
  linarith only [side]

end B0018
