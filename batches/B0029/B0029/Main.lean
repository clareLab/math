module

public import B0029.Bound
public import B0029.ResidueColoring.Uniform
public import B0029.ResidueColoring.Approx
public import B0029.Words.Three
public import B0029.Statements.Main

@[expose] public section

namespace B0029
open Statements

theorem hasPartition_small_degree {n d : ℕ} (pos : 1 ≤ d) (small : d ≤ 3) (nd : d ≤ n) :
    HasPartition n d (optimalQ n d) := by
  obtain rfl | rfl | rfl : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · have eq : optimalQ n 1 = (n + 1) / 2 := by unfold optimalQ; omega
    rw [eq]
    exact Words.One.hasPartition_one n nd
  · exact Words.Two.hasPartition_two n nd
  · exact Words.Three.hasPartition_three n nd

theorem layer_intervals : LayerIntervals := by
  refine ⟨fun _ _ _ nd h => le_optimalQ nd h,
    fun _ _ pos nd cut => hasPartition_optimalQ_of_le pos nd cut,
    fun _ _ pos small nd => hasPartition_small_degree pos small nd,
    fun _ _ pos nd => ResidueColoring.hasPartition_div pos nd,
    fun _ _ pos nd => ?_, fun _ _ pos => hasPartition_sqrt pos⟩
  obtain ⟨q, h, bound⟩ := ResidueColoring.approximation pos nd
  exact ⟨q, bound, h⟩

end B0029
