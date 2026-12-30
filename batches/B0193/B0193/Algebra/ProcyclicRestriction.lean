module

public import B0193.Algebra.ProcyclicQuotient
public import B0193.Algebra.AdditiveSeparation
public import B0193.Algebra.AbelianProPLift
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

theorem procyclic_restriction : Statements.ProcyclicRestriction := by
  intro p hp G D Y ι _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S f e s g c y N T
    hf sf hk he hs hc hn hb hg hT hS
  let J := relations c y
  obtain ⟨ht, F, hF, _, hcoord, hker⟩ :=
    procyclic_quotient p Y D ι e s g c y he hs hc hn hb hg
  let : T2Space (Y ⧸ J) := ht
  let : T2Space (Multiplicative (Y ⧸ J)) := ht
  have hd : IsClosed (J : Set Y) := closed_relations c y hc
  let : TotallySeparatedSpace (Y ⧸ J) := additive_separation Y J.toAddSubgroup hd
  have hFT : T ⊆ F.ker := by
    rw [hker]
    have hl : Subgroup.closure T ≤ commutator D ⊔ Subgroup.closure T := le_sup_right
    exact fun _ hx => Subgroup.le_topologicalClosure _ (hl (Subgroup.subset_closure hx))
  have hkill : S ⊆ (F.comp f).ker := by
    intro w hw
    obtain ⟨t, u, hu, hw'⟩ := hS w hw
    have hl : (Subgroup.zpowers u).topologicalClosure ≤ F.ker :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr (hFT hu))
        (isClosed_eq hF continuous_const)
    have ha := MonoidHom.mem_ker.mp (hl hw')
    rw [map_mul, map_mul, map_inv, mul_comm (F t), mul_assoc,
      mul_inv_cancel, mul_one] at ha
    exact ha
  let : CompactSpace (Y ⧸ J) := ⟨by
    rw [← J.mkQ_surjective.range_eq]
    exact isCompact_range J.continuous_mkQ⟩
  obtain ⟨a, ⟨_, ha⟩, _⟩ :=
    (abelian_pro_p_lift p G S (Y ⧸ J) (F.comp f) (hF.comp hf)).mp hkill
  obtain ⟨_, hns, _, htN, _⟩ := abelian_pro_p_quotient p G S
  let : TotallySeparatedSpace (G ⧸ N) := htN
  let q := QuotientGroup.mk' N
  have hle : f.ker ≤ q.ker := by
    rw [show q.ker = N from QuotientGroup.ker_mk' N]
    exact hk
  let b := f.liftOfSurjective sf ⟨q, hle⟩
  have hbf (x : G) : b (f x) = q x :=
    f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sf) _ x
  have cb : Continuous b := by
    apply (hf.isClosedMap.isQuotientMap hf sf).continuous_iff.mpr
    simp only [Function.comp_def, hbf]
    exact QuotientGroup.continuous_mk
  have hl : F.ker ≤ b.ker := by
    rw [hker]
    apply Subgroup.topologicalClosure_minimal _ _ (isClosed_eq cb continuous_const)
    refine sup_le (Group.Abelianization.commutator_le_ker b) ((Subgroup.closure_le _).mpr ?_)
    intro t ht'
    obtain ⟨w, hw, rfl⟩ := hT ht'
    change b (f w) = 1
    rw [hbf]
    exact (QuotientGroup.eq_one_iff _).mpr (hns hw)
  intro x
  have h0 : s 0 = 1 := by simpa using hn 0
  have hx : e (.ofAdd x) ∈ F.ker ↔ x ∈ J := by
    have h := hcoord x 0
    rw [h0, mul_one] at h
    rw [MonoidHom.mem_ker, h]
    exact Submodule.Quotient.mk_eq_zero J
  rw [← hx]
  constructor
  · rintro ⟨z, hz, heq⟩
    rw [← heq]
    change F.comp f z = 1
    rw [← ha, MonoidHom.comp_apply]
    rw [show QuotientGroup.mk' N z = 1 from (QuotientGroup.eq_one_iff _).mpr hz, map_one]
  · intro hm
    obtain ⟨w, hw⟩ := sf (e (.ofAdd x))
    have hu := MonoidHom.mem_ker.mp (hl hm)
    rw [← hw, hbf] at hu
    exact ⟨w, (QuotientGroup.eq_one_iff _).mp hu, hw⟩

end B0193
