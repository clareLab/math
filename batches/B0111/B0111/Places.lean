module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Divisors

@[expose] public section

noncomputable section

namespace B0111

open Finset

variable {ι : Type*} [DecidableEq ι]

def placesUpTo (places : ℕ → Finset ι) (N : ℕ) : Finset ι := (range (N + 1)).biUnion places

section

variable {deg : ι → ℕ} {places : ℕ → Finset ι} (hmem : ∀ v d, v ∈ places d ↔ deg v = d)
include hmem

theorem mem_placesUpTo {N : ℕ} {v : ι} : v ∈ placesUpTo places N ↔ deg v ≤ N := by
  simp only [placesUpTo, mem_biUnion, mem_range, hmem]
  constructor
  · rintro ⟨d, hd, rfl⟩
    omega
  · intro h
    exact ⟨_, by omega, rfl⟩

theorem placesUpTo_mono : Monotone (placesUpTo places) := fun _ _ h _ hv =>
  (mem_placesUpTo hmem).2 (((mem_placesUpTo hmem).1 hv).trans h)

omit [DecidableEq ι] in
theorem places_pairwiseDisjoint (s : Finset ℕ) : (s : Set ℕ).PairwiseDisjoint places :=
  fun d _ d' _ hd => Finset.disjoint_left.mpr fun v hv hv' =>
    hd (((hmem v d).1 hv).symm.trans ((hmem v d').1 hv'))

theorem sum_placesUpTo {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ι → M) :
    ∑ v ∈ placesUpTo places N, g v = ∑ d ∈ range (N + 1), ∑ v ∈ places d, g v :=
  sum_biUnion (places_pairwiseDisjoint hmem _)

omit [DecidableEq ι] in
theorem sum_places_pow (d : ℕ) (ρ : ℝ) :
    ∑ v ∈ places d, ρ ^ deg v = (places d).card * ρ ^ d := by
  rw [sum_congr rfl fun v hv => by rw [(hmem v d).1 hv], sum_const, nsmul_eq_mul]

end

theorem sum_range_pow_le {q : ℝ} (hq : 2 ≤ q) (m : ℕ) : ∑ d ∈ range (m + 1), q ^ d ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 ≤ q ^ m := by positivity
    nlinarith

theorem sum_range_geometric_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ d ∈ range n, r ^ d ≤ (1 - r)⁻¹ :=
  sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_of_lt_one h0 h1)

theorem summable_pow_deg {deg : ι → ℕ} {places : ℕ → Finset ι}
    (hmem : ∀ v d, v ∈ places d ↔ deg v = d) {q : ℕ}
    (hcard : ∀ d, ((places d).card : ℝ) ≤ 2 * (q : ℝ) ^ d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hqρ : q * ρ < 1) : Summable fun v => ρ ^ deg v := by
  refine summable_of_sum_le (c := 2 * (1 - q * ρ)⁻¹) (fun v => by positivity) fun s => ?_
  set D := s.sup deg
  have hs : s ⊆ placesUpTo places D := fun v hv => (mem_placesUpTo hmem).2 (le_sup hv)
  calc ∑ v ∈ s, ρ ^ deg v ≤ ∑ v ∈ placesUpTo places D, ρ ^ deg v :=
        sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = ∑ d ∈ range (D + 1), (places d).card * ρ ^ d := by
      rw [sum_placesUpTo hmem]
      exact sum_congr rfl fun d _ => sum_places_pow hmem d ρ
    _ ≤ ∑ d ∈ range (D + 1), 2 * ((q : ℝ) * ρ) ^ d := by
      refine sum_le_sum fun d _ => ?_
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcard d) (by positivity)
    _ = 2 * ∑ d ∈ range (D + 1), ((q : ℝ) * ρ) ^ d := by rw [mul_sum]
    _ ≤ 2 * (1 - q * ρ)⁻¹ := by
      gcongr
      exact sum_range_geometric_le (by positivity) hqρ _

end B0111
