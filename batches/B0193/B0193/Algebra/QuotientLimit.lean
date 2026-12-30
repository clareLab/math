module

public import B0193.Statements.Main
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected
import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace B0193

theorem closed_add_subgroup_sup {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
    (J Z : AddSubgroup M) (hj : IsClosed (J : Set M)) (hz : IsClosed (Z : Set M)) :
    IsClosed (↑(J ⊔ Z) : Set M) := by
  let f := fun u : M × M => u.1 + u.2
  have he : (↑(J ⊔ Z) : Set M) = f '' ((J : Set M) ×ˢ (Z : Set M)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact AddSubgroup.mem_sup.mpr ⟨a, ha, b, hb, rfl⟩
  rw [he]
  exact ((hj.isCompact.prod hz.isCompact).image
    (continuous_fst.add continuous_snd)).isClosed

theorem quotient_limit : Statements.QuotientLimit := by
  intro M _ _ _ _ _ _ J hJ hc ho Z hz x hx
  let S := fun n => {y : M | y - x n ∈ J n ⊔ Z}
  have hs (n : ℕ) : S (n + 1) ⊆ S n := by
    intro y hy
    have hu : y - x (n + 1) ∈ J n ⊔ Z :=
      (show J (n + 1) ⊔ Z ≤ J n ⊔ Z from sup_le_sup_right (hJ (Nat.le_succ n)) _) hy
    exact show y - x n ∈ J n ⊔ Z by
      simpa only [sub_add_sub_cancel] using (J n ⊔ Z).add_mem hu (hx n)
  have hn (n : ℕ) : (S n).Nonempty :=
    ⟨x n, show x n - x n ∈ J n ⊔ Z by rw [sub_self]; exact zero_mem _⟩
  have hcl (n : ℕ) : IsClosed (S n) :=
    (closed_add_subgroup_sup (J n) Z (hc n) hz).preimage
      (continuous_id.sub continuous_const)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hs hn (hcl 0).isCompact hcl
  have hm (n : ℕ) : y - x n ∈ J n ⊔ Z := Set.mem_iInter.mp hy n
  refine ⟨QuotientAddGroup.mk y, ⟨y, rfl, hm⟩, ?_⟩
  rintro _ ⟨z, rfl, h⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  let H : ClosedAddSubgroup M := ⟨Z, hz⟩
  change z - y ∈ H.toAddSubgroup
  rw [ProfiniteGrp.closedAddSubgroup_eq_sInf_open H]
  apply AddSubgroup.mem_sInf.mpr
  intro U hU
  obtain ⟨n, hu⟩ := ho U hU.1
  apply (show J n ⊔ Z ≤ U from sup_le hu hU.2)
  simpa only [sub_sub_sub_cancel_right] using (J n ⊔ Z).sub_mem (h n) (hm n)

end B0193
