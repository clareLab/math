module

public import B0141.LargePrimeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter Statements
open scoped Classical
noncomputable section

variable {b K N : ℕ} {C : ℝ}

def lowOrder (K : ℕ) (C : ℝ) := 2*C^2+C+4*C*K+(smallPrimeConstant K+2*C)*K

theorem largePrimeOffsets_card_ge_of (hb : b = 1 ∨ b = 3) (big : 3 ≤ K) (start : 2 ≤ N) (pc : 1 ≤ C)
    (bound : ∀ X : ℕ, theta (fun _ => 1) X ≤ C*X)
    (hpc : ((primesLE (K*N)).card:ℝ)*Real.log (↑(K*N:ℕ)) ≤ 2*↑(K*N:ℕ))
    (strong : 1 ≤ Real.log N) (bd : lowOrder K C ≤ 0.0001*Real.log N)
    (d : diagonalSum b N.sqrt ≤ 0.50001*Real.log N.sqrt^2)
    (law : MertensIntervalBounds (rootWeight b) (Real.log N) N.sqrt (breakPoint N) (K*N)) :
    0.5571*N ≤ ((largePrimeOffsets b N (K*N)).card:ℝ) := by
  have lg : 0 < Real.log N := by linarith
  obtain ⟨_, l, h, br, sl, sh⟩ := breakPoint_bounds start
  have wide : N ≤ K*N := Nat.le_mul_of_pos_left _ (by omega)
  have fit : 2*N ≤ K*N := by nlinarith [Nat.mul_le_mul big (le_refl N)]
  have size := h.trans wide
  have top := l.trans size
  have high : diagonalSum b N.sqrt ≤ 0.12501*Real.log N^2 := by
    have low := Real.log_natCast_nonneg N.sqrt
    linarith only [d, pow_le_pow_left₀ (by positivity) sl 2, sq_nonneg (Real.log N)]
  have first := smallPrimeSum_le hb N big pc bound strong (Nat.sqrt_le' N) high law.zHigh
  have last := largePrimeSum_le hb N (K*N) big lg.le sh bound
  have final := last.trans (add_le_add
    (mul_le_mul_of_nonneg_left (weightedPrimeSumIoc_le br l size lg.le law)
      (Nat.cast_nonneg (α:=ℝ) N))
    le_rfl)
  have coarse := sum_residual_le hb fit big (Nat.le_mul_of_pos_right _ (by omega)) hpc bound
  have ctr := sum_offset_weight_bound hb K fit top lg.le le_rfl
  change (∑ i ∈ range N, residual b K N (K*N) i) ≤ _ at coarse
  rw [Nat.cast_mul] at coarse final
  unfold lowOrder at bd
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.log N^2)
  linarith only [ctr, first, mul_le_mul_of_nonneg_left final lg.le,
    mul_le_mul_of_nonneg_left coarse lg.le, mul_le_mul_of_nonneg_right bd
      (show 0 ≤ (N:ℝ)*Real.log N by positivity),
    show 0 ≤ (N:ℝ)*Real.log N^2 by positivity]

theorem largePrimeOffsets_card_ge (hb : b = 1 ∨ b = 3) (big : 3 ≤ K) :
    ∀ᶠ N : ℕ in atTop, 0.5571*N ≤ ((largePrimeOffsets b N (K*N)).card:ℝ) := by
  obtain ⟨C, pc, bound⟩ := theta_le_mul
  obtain ⟨B, h⟩ := eventually_atTop.mp card_primes_mul_log_le
  obtain ⟨D, s⟩ := eventually_atTop.mp (diagonalSum_le hb)
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (2:ℕ), eventually_ge_atTop (D^2),
    tendsto_log_nat.eventually (eventually_ge_atTop 1),
    tendsto_log_nat.eventually (eventually_ge_atTop (10000*lowOrder K C)),
    eventually_mertensIntervalBounds (rootWeight_hasWeightedPNT hb) (show 0 < K by omega)]
    with N high start large strong tot law
  have low := Nat.le_mul_of_pos_left N (show 0 < K by omega)
  exact largePrimeOffsets_card_ge_of hb big start pc bound (h _ (high.trans low)) strong
    (by linarith only [tot]) (s _ (Nat.le_sqrt'.mpr large)) law

theorem newPrime_of_mem_largePrimeOffsets (big : 4 ≤ K) {i : ℕ}
    (hi : i ∈ largePrimeOffsets b N (K*N)) :
    i < N ∧ HasNewPrimeFactorAbove b (K*N) (N+i) := by
  obtain ⟨entry, l⟩ := mem_filter.mp hi
  have u := mem_range.mp entry
  have bound : 2*(N+i) ≤ K*N := by nlinarith [Nat.mul_le_mul big (le_refl N)]
  unfold value at l
  exact ⟨u, newPrimeFactor_of bound l⟩

theorem dyadicCount_newPrime_ge (hb : b = 1 ∨ b = 3) (big : 4 ≤ K) :
    ∀ᶠ N : ℕ in atTop, 0.5571*N ≤ (dyadicCount (HasNewPrimeFactorAbove b (K*N)) N : ℝ) := by
  filter_upwards [largePrimeOffsets_card_ge hb (show 3 ≤ K by omega)] with N h
  exact h.trans (Nat.cast_le.mpr (card_le_dyadicCount _ (largePrimeOffsets b N (K*N))
    fun _ hi => newPrime_of_mem_largePrimeOffsets big hi))

end
end B0141
