module

public import B0029.Depth
public import B0029.Blocks.Uniform
public import B0029.Blocks.Approx
public import B0029.Words.Three
public import B0029.Statements.Main

@[expose] public section

namespace B0029
open Statements

theorem small_degree {n d : ℕ} (pos : 1 ≤ d) (small : d ≤ 3) (nd : d ≤ n) :
    Reaches n d (target n d) := by
  obtain rfl | rfl | rfl : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · have eq : target n 1 = (n + 1) / 2 := by unfold target; omega
    rw [eq]
    exact Words.One.half n nd
  · exact (Words.Two.sharp n nd).1
  · exact (Words.Three.sharp n nd).1

theorem layer_intervals : LayerIntervals := by
  refine ⟨fun _ _ _ nd h => ceiling nd h, fun _ _ pos nd cut => (range_sharp pos nd cut).1,
    fun _ _ pos small nd => small_degree pos small nd, fun _ _ pos nd => Blocks.uniform pos nd,
    fun _ _ pos nd => ?_, fun _ _ pos => uniform pos⟩
  obtain ⟨q, h, bound⟩ := Blocks.approximation pos nd
  exact ⟨q, bound, h⟩

end B0029
