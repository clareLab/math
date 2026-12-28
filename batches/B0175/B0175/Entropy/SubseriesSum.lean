module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace B0175

open Filter Topology ENNReal

noncomputable def greedyPartialSum (w : ℕ → ℝ≥0∞) (x : ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 => if greedyPartialSum w x k + w k ≤ x then greedyPartialSum w x k + w k
      else greedyPartialSum w x k

def greedySet (w : ℕ → ℝ≥0∞) (x : ℝ≥0∞) : Set ℕ :=
  {k | greedyPartialSum w x k + w k ≤ x}

theorem greedyPartialSum_eq_sum (w : ℕ → ℝ≥0∞) (x : ℝ≥0∞) :
    ∀ k, greedyPartialSum w x k = ∑ i ∈ Finset.range k, (greedySet w x).indicator w i
  | 0 => by simp [greedyPartialSum]
  | k + 1 => by
    rw [Finset.sum_range_succ, ← greedyPartialSum_eq_sum w x k, greedyPartialSum]
    by_cases h : greedyPartialSum w x k + w k ≤ x
    · simp only [h, ↓reduceIte, Set.indicator_of_mem (show k ∈ greedySet w x from h)]
    · have hk : k ∉ greedySet w x := h
      simp only [h, ↓reduceIte, Set.indicator, hk, add_zero]

theorem greedyPartialSum_le (w : ℕ → ℝ≥0∞) (x : ℝ≥0∞) : ∀ k, greedyPartialSum w x k ≤ x
  | 0 => by simp [greedyPartialSum]
  | k + 1 => by
    rw [greedyPartialSum]
    split_ifs with h
    · exact h
    · exact greedyPartialSum_le w x k

theorem exists_tsum_indicator_eq {w : ℕ → ℝ≥0∞} (hw : ∀ k, w k ≠ ⊤)
    (h0 : Tendsto w atTop (𝓝 0)) (hsum : ∑' k, w k = ⊤) (x : ℝ≥0∞) :
    ∃ T : Set ℕ, ∑' k, T.indicator w k = x := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · exact ⟨Set.univ, by simpa using hsum⟩
  refine ⟨greedySet w x, ?_⟩
  set S := ∑' k, (greedySet w x).indicator w k with hSdef
  have hS : S = ⨆ k, greedyPartialSum w x k := by
    rw [hSdef, ENNReal.tsum_eq_iSup_nat]
    simp_rw [greedyPartialSum_eq_sum]
  have hSx : S ≤ x := by
    rw [hS]
    exact iSup_le (greedyPartialSum_le w x)
  refine le_antisymm hSx (not_lt.mp fun hlt => ?_)
  have hpos : 0 < x - S := tsub_pos_of_lt hlt
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ k ≥ k₀, w k < x - S :=
    eventually_atTop.mp (h0.eventually (gt_mem_nhds hpos))
  have hmem : ∀ k ≥ k₀, k ∈ greedySet w x := by
    intro k hk
    show greedyPartialSum w x k + w k ≤ x
    have h1 : greedyPartialSum w x k ≤ S := by
      rw [hS]
      exact le_iSup (greedyPartialSum w x) k
    calc greedyPartialSum w x k + w k ≤ S + (x - S) := add_le_add h1 (hk₀ k hk).le
      _ = x := add_tsub_cancel_of_le hSx
  have htail : ∑' k, w (k + k₀) = ⊤ := by
    by_contra hne
    have hfin : ∑ i ∈ Finset.range k₀, w i ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => hw i
    have := Summable.sum_add_tsum_nat_add' (f := w) (k := k₀) CompleteLattice.summable
    rw [hsum] at this
    exact ENNReal.add_ne_top.mpr ⟨hfin, hne⟩ this
  have hle : ∑' k, w (k + k₀) ≤ S := by
    calc ∑' k, w (k + k₀) = ∑' k, (greedySet w x).indicator w (k + k₀) := by
          congr 1
          ext k
          exact (Set.indicator_of_mem (hmem _ (Nat.le_add_left _ _)) w).symm
      _ ≤ S := tsum_comp_le_tsum_of_injective (add_left_injective k₀) _
  rw [htail, top_le_iff] at hle
  rw [hle, top_le_iff] at hSx
  exact hx hSx

end B0175
