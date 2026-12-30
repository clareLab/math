module

public import B0193.Algebra.SubgroupExtension
public import B0193.Algebra.AbelianProPMap
public import B0193.Algebra.AbelianProPQuotient
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.Abelianization.Defs

public section

namespace B0193

theorem restriction_relations : Statements.RestrictionRelations := by
  intro p hp G _ _ _ _ _ _ H I _ S hH hI hi ht
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : CompactSpace I := isCompact_iff_compactSpace.mp hI.isCompact
  let U := abelianProPKernel p (H.subtype ⁻¹' S)
  let N := abelianProPKernel p S
  let D := inertiaDifferences H I S
  let W := (U ⊔ Subgroup.closure D).topologicalClosure
  obtain ⟨hn, hs, _⟩ := abelian_pro_p_quotient p G S
  have hc : commutator G ≤ N := le_iInf fun i => i.property.2.1
  apply le_antisymm
  · intro x hx
    let L : ClosedSubgroup H := ⟨W, isClosed_closure⟩
    change x ∈ L.toSubgroup
    rw [ProfiniteGrp.closedSubgroup_eq_sInf_open L]
    apply Subgroup.mem_sInf.mpr
    intro V hV
    have hw : U ⊔ Subgroup.closure D ≤ V :=
      (Subgroup.le_topologicalClosure _).trans hV.2
    have hu := (sup_le_iff.mp hw).1
    have hd := (Subgroup.closure_le V).mp (sup_le_iff.mp hw).2
    have hv : commutator H ≤ V :=
      le_trans (show commutator H ≤ U from le_iInf fun i => i.property.2.1) hu
    let : V.Normal := Subgroup.Normal.of_commutator_le H hv
    have : IsMulCommutative (H ⧸ V) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hv
    let : DiscreteTopology (H ⧸ V) := QuotientGroup.discreteTopology hV.1
    let f := QuotientGroup.mk' V
    have hf (h : H) (hh : h ∈ V) : f h = 1 := (QuotientGroup.eq_one_iff _).mpr hh
    have h1 (h : H) (hh : h.val ∈ I) : f h = 1 :=
      hf h (hu (Subgroup.mem_iInf.mpr fun i => i.property.2.2.1 (hi hh)))
    have h2 (i : I) (h : H) : f (MulAut.conjNormal i.val h) = f h := by
      have he := hf _ (hd (show MulAut.conjNormal i.val h * h⁻¹ ∈ D from
        Or.inl ⟨i, h, rfl⟩))
      rwa [map_mul, map_inv, mul_inv_eq_one] at he
    obtain ⟨F, cf, hF⟩ := subgroup_extension H I ht f QuotientGroup.continuous_mk h1 h2
    have hS : S ⊆ F.ker := by
      intro g hg
      obtain ⟨h, i, rfl⟩ := ht g
      change F (h.val * i.val) = 1
      rw [hF]
      exact hf h (hd (Or.inr ⟨i, hg⟩))
    obtain ⟨k, hk⟩ := (abelian_pro_p_quotient p H (H.subtype ⁻¹' S)).2.2.2.2
      V hV.1 hu
    have he (g : G) : g ^ (p ^ k) ∈ F.ker := by
      obtain ⟨h, i, rfl⟩ := ht g
      rw [MonoidHom.mem_ker, map_pow, hF, ← map_pow]
      exact hf _ (hk h)
    have ho : IsOpen (F.ker : Set G) := (isOpen_discrete {1}).preimage cf
    have hz : F (x.val * (1 : I).val) = 1 := by
      rw [Subgroup.coe_one, mul_one]
      exact (Subgroup.mem_iInf.mp (show x.val ∈ N from hx))
        ⟨F.ker, ho, Group.Abelianization.commutator_le_ker F, hS, k, he⟩
    rw [hF] at hz
    exact (QuotientGroup.eq_one_iff _).mp hz
  · apply Subgroup.topologicalClosure_minimal _ _ (hn.preimage continuous_subtype_val)
    refine sup_le ?_ ((Subgroup.closure_le _).mpr ?_)
    · exact (abelian_pro_p_map p H G _ S H.subtype continuous_subtype_val
        (fun _ hx => hx)).1
    · rintro x (⟨i, h, rfl⟩ | ⟨i, h⟩)
      · exact hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top i.val)
          (Subgroup.mem_top h.val))
      · have he := N.mul_mem (hs h) (N.inv_mem (hs (hi i.property)))
        rw [mul_inv_cancel_right] at he
        exact he

end B0193
