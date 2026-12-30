module

public import B0193.Statements.Main
import Mathlib.Topology.Algebra.OpenSubgroup

public section

namespace B0193

theorem abelian_pro_p_quotient : Statements.AbelianProPQuotient := by
  intro p _ G _ _ _ _ S
  let ι := {U : Subgroup G // IsOpen (U : Set G) ∧ commutator G ≤ U ∧ S ⊆ U ∧
    ∃ n : ℕ, ∀ x : G, x ^ (p ^ n) ∈ U}
  let N := abelianProPKernel p S
  have hm (x : G) : x ∈ N ↔ ∀ i : ι, x ∈ i.val := Subgroup.mem_iInf
  have hc (i : ι) : IsClosed (i.val : Set G) := i.val.isClosed_of_isOpen i.property.1
  have he : (N : Set G) = ⋂ i : ι, (i.val : Set G) := Subgroup.coe_iInf
  refine ⟨he.symm ▸ isClosed_iInter hc, fun x hx => (hm x).mpr fun i =>
    i.property.2.2.1 hx, Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
      (fun x hx => (hm x).mpr fun i => i.property.2.1 hx), ?_, ?_⟩
  · apply totallySeparatedSpace_iff_exists_isClopen.mpr
    intro a b hab
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    have h : ¬ ∀ i : ι, x⁻¹ * y ∈ i.val := fun h =>
      hab (QuotientGroup.eq.mpr ((hm _).mpr h))
    obtain ⟨i, hi⟩ := not_forall.mp h
    let : i.val.Normal := Subgroup.Normal.of_commutator_le G i.property.2.1
    let : DiscreteTopology (G ⧸ i.val) := QuotientGroup.discreteTopology i.property.1
    have hle : N ≤ (QuotientGroup.mk' i.val).ker := by
      rw [QuotientGroup.ker_mk']
      exact fun z hz => (hm z).mp hz i
    let f := QuotientGroup.lift N (QuotientGroup.mk' i.val) hle
    have hf : Continuous f := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
      QuotientGroup.continuous_mk
    refine ⟨_, (isClopen_discrete {(x : G ⧸ i.val)}).preimage hf, rfl, ?_⟩
    exact fun hy => hi (QuotientGroup.eq.mp (show (y : G ⧸ i.val) = x from hy).symm)
  · intro V ho hs
    have hd : Disjoint Vᶜ (⋂ i : ι, (i.val : Set G)) := by
      rw [← he]
      exact Set.disjoint_left.mpr fun _ hv hn => hv (hs hn)
    obtain ⟨t, ht⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed _ hc hd
    choose n hn using fun i : ι => i.property.2.2.2
    refine ⟨t.sup n, fun x => ?_⟩
    by_contra hx
    apply Set.disjoint_left.mp ht hx
    refine Set.mem_iInter₂.mpr fun i hi => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hi)
    rw [hk, pow_add, pow_mul]
    exact i.val.pow_mem (hn i x) _

end B0193
