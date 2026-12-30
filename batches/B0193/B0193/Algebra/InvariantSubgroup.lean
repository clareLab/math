module

public import B0193.Algebra.RadicalContraction
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

theorem invariant_subgroup (R : Type) [CommRing R] [TopologicalSpace R] [CompactSpace R]
    {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M] [ContinuousSMul R M]
    (Z : AddSubgroup M) (hz : IsClosed (Z : Set M))
    (r : R) (hr : r ∈ Ring.jacobson R) (hZ : ∀ x ∈ Z, r • x ∈ Z)
    (S : Set M) (hs : ∀ x ∈ S, ∃ y ∈ S, x - r • y ∈ Z) : S ⊆ Z := by
  let V := fun n : ℕ => Set.range (fun x : M => r ^ n • x)
  have hd : Antitone V := by
    apply antitone_nat_of_succ_le
    rintro n _ ⟨x, rfl⟩
    exact ⟨r • x, by simp only [pow_succ, mul_smul]⟩
  have hc : ∀ n, ∀ x ∈ V (n + 1), ∃ y ∈ V n, ∃ a ∈ Ring.jacobson R, x = a • y := by
    rintro n _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, r, hr, by simp only [pow_succ', mul_smul]⟩
  have approx (n : ℕ) (x : M) (hx : x ∈ S) : ∃ y : M, x - r ^ n • y ∈ Z := by
    induction n generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, hxy⟩ := hs x hx
      obtain ⟨z, hz'⟩ := ih y hy
      refine ⟨z, ?_⟩
      rw [pow_succ', mul_smul, ← sub_add_sub_cancel x (r • y), ← smul_sub]
      exact Z.add_mem hxy (hZ _ hz')
  intro x hx
  let H : ClosedAddSubgroup M := ⟨Z, hz⟩
  change x ∈ H.toAddSubgroup
  rw [ProfiniteGrp.closedAddSubgroup_eq_sInf_open H]
  apply AddSubgroup.mem_sInf.mpr
  intro U hU
  obtain ⟨n, hn⟩ := radical_contraction R M V hd hc U hU.1
  obtain ⟨y, hy⟩ := approx n x hx
  simpa only [sub_add_cancel] using U.add_mem (hU.2 hy) (hn (a := r ^ n • y) ⟨y, rfl⟩)

end B0193
