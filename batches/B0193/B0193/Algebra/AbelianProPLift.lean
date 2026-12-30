module

public import B0193.Algebra.AbelianProPQuotient
public import B0193.Algebra.PadicScalars
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected
import Mathlib.GroupTheory.Abelianization.Defs

public section

namespace B0193

theorem abelian_pro_p_lift : Statements.AbelianProPLift := by
  intro p hp G _ _ _ S M _ μ _ _ _ _ _ hc f hf
  let N := abelianProPKernel p S
  constructor
  · intro hs
    have hr (U : AddSubgroup M) (ho : IsOpen (U : Set M)) :
        ∃ n : ℕ, ∀ x : M, p ^ n • x ∈ U := by
      have hs' : ({0} : Set (PadicInt p)) ×ˢ (Set.univ : Set M) ⊆
          (fun z : PadicInt p × M => z.1 • z.2) ⁻¹' (U : Set M) := by
        rintro ⟨r, x⟩ ⟨hr, _⟩
        obtain rfl : r = 0 := hr
        simp
      obtain ⟨A, B, ha, _, hz, hb, h⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ
          (ho.preimage continuous_smul) hs'
      have hlt : ‖(p : PadicInt p)‖ < 1 := by
        rw [PadicInt.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
      obtain ⟨n, hn⟩ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).eventually
        (ha.mem_nhds (hz (Set.mem_singleton _))) |>.exists
      refine ⟨n, fun x => ?_⟩
      rw [← Nat.cast_smul_eq_nsmul (PadicInt p), Nat.cast_pow]
      exact h (a := ((p : PadicInt p) ^ n, x)) ⟨hn, hb (Set.mem_univ _)⟩
    have hle : N ≤ f.ker := by
      intro x hx
      let H : ClosedAddSubgroup M :=
        ⟨⊥, show IsClosed ({0} : Set M) from isClosed_singleton⟩
      change (f x).toAdd ∈ H.toAddSubgroup
      rw [ProfiniteGrp.closedAddSubgroup_eq_sInf_open H]
      apply AddSubgroup.mem_sInf.mpr
      intro U hu
      obtain ⟨n, hn⟩ := hr U hu.1
      let V := U.toSubgroup.comap f
      have hv : f.ker ≤ V := by
        intro a ha
        change f a ∈ U.toSubgroup
        rw [MonoidHom.mem_ker.mp ha]
        exact U.toSubgroup.one_mem
      have ho : IsOpen (V : Set G) := hu.1.preimage (continuous_toAdd.comp hf)
      have he : ∀ a : G, a ^ (p ^ n) ∈ V := by
        intro a
        change (f (a ^ (p ^ n))).toAdd ∈ U
        rw [map_pow, toAdd_pow]
        exact hn _
      exact (Subgroup.mem_iInf.mp hx)
        ⟨V, ho, (Group.Abelianization.commutator_le_ker f).trans hv,
          fun _ ha => hv (hs ha), n, he⟩
    let g := QuotientGroup.lift N f hle
    refine ⟨g, ⟨(QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr hf, rfl⟩, ?_⟩
    rintro u ⟨_, hu⟩
    apply MonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact DFunLike.congr_fun hu a
  · rintro ⟨g, ⟨_, hg⟩, _⟩ x hx
    have h : x ∈ N := Subgroup.mem_iInf.mpr fun i => i.property.2.2.1 hx
    change f x = 1
    rw [← hg, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).mpr h, map_one]

end B0193
