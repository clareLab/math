module

public import B0198.Arithmetic.LatticeCells
public import Mathlib.Analysis.Convex.Topology

public section

namespace B0198.Arithmetic

open Bornology MeasureTheory Metric Module Set
open scoped Pointwise symmDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_boundary_layer {s : Set E} {x y : E} {r : ℝ} (hd : dist y x ≤ r)
    (h : ¬ (x ∈ s ↔ y ∈ s)) : x ∈ cthickening r (frontier s) := by
  by_contra hn
  have hc : closedBall x r ⊆ interior s ∪ (closure s)ᶜ := by
    intro z hz
    by_cases hz' : z ∈ closure s
    · left
      by_contra hi
      exact hn (mem_cthickening_of_dist_le x z r _ ⟨hz', hi⟩
        ((dist_comm _ _).trans_le hz))
    · exact Or.inr hz'
  have hx : x ∈ closedBall x r := mem_closedBall_self (dist_nonneg.trans hd)
  apply h
  rcases (convex_closedBall x r).isPreconnected.subset_or_subset isOpen_interior
    isClosed_closure.isOpen_compl (Set.disjoint_left.mpr
      fun _ hi ho => ho (subset_closure (interior_subset hi))) hc with hl | hr
  · exact iff_of_true (interior_subset (hl hx)) (interior_subset (hl hd))
  · exact iff_of_false (fun h => hr hx (subset_closure h)) (fun h => hr hd (subset_closure h))

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem cellUnion_boundary (a : E) (s : Set E) {R r : ℝ} (hr : 0 < r)
    (hR : latticeCell L ⊆ closedBall 0 R) :
    (r⁻¹ • cellUnion L a (r • s)) ∆ s ⊆ cthickening (r⁻¹ * R) (frontier s) := by
  intro x hx
  have aux (z : L) (hz : r • x - (a + z.val) ∈ latticeCell L)
      (hd : ¬ (x ∈ s ↔ a + z.val ∈ r • s)) :
      x ∈ cthickening (r⁻¹ * R) (frontier s) := by
    apply mem_boundary_layer (y := r⁻¹ • (a + z.val))
    · have h := hR hz
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm] at h
      rw [dist_comm, ← inv_smul_smul₀ hr.ne' x, dist_smul₀, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
    · rwa [← Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  rcases hx with ⟨hx, h⟩ | ⟨h, hx⟩
  · rw [Set.mem_inv_smul_set_iff₀ hr.ne'] at hx
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
    exact aux z.val hz (fun he => h (he.mpr z.property))
  · rw [Set.mem_inv_smul_set_iff₀ hr.ne'] at hx
    obtain ⟨z, hz, _⟩ := latticeCell_unique L (r • x - a)
    rw [← sub_add_eq_sub_sub] at hz
    exact aux z hz (fun he => hx (Set.mem_iUnion.mpr ⟨⟨z, he.mp h⟩, hz⟩))

end B0198.Arithmetic
