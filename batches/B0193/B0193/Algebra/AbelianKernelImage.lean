module

public import B0193.Algebra.CompactImageSpan
public import B0193.Algebra.AbelianProPLift
public import B0193.Algebra.AdditiveSeparation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

theorem abelian_kernel_image : Statements.AbelianKernelImage := by
  intro p d hp G _ _ _ _ S f cf u
  let V := Fin d → PadicInt p
  let L := Submodule.span (PadicInt p) (u '' S)
  let N := abelianProPKernel p S
  obtain ⟨hc, hs, _⟩ := abelian_pro_p_quotient p G S
  apply Set.Subset.antisymm
  · have hl : IsClosed (L : Set V) :=
      (Submodule.isCompact_of_fg (IsNoetherian.noetherian L)).isClosed
    let : TotallySeparatedSpace (V ⧸ L) := additive_separation V L.toAddSubgroup hl
    let : CompactSpace (V ⧸ L) := ⟨by
      rw [← Set.range_eq_univ.mpr L.mkQ_surjective]
      exact isCompact_range L.continuous_mkQ⟩
    let q : G →* Multiplicative (V ⧸ L) := L.mkQ.toAddMonoidHom.toMultiplicative.comp f
    have cq : Continuous q := continuous_ofAdd.comp
      (L.continuous_mkQ.comp (continuous_toAdd.comp cf))
    have hq : S ⊆ q.ker := fun g hg =>
      congrArg Multiplicative.ofAdd ((Submodule.Quotient.mk_eq_zero L).mpr
        (Submodule.subset_span (Set.mem_image_of_mem u hg)))
    obtain ⟨a, ⟨_, ha⟩, _⟩ := (abelian_pro_p_lift p G S (V ⧸ L) q cq).mp hq
    rintro _ ⟨x, hx, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero L).mp
    apply Multiplicative.ofAdd.injective
    change q x = 1
    rw [← ha, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  · have he : (Submodule.span (PadicInt p) (u '' (N : Set G)) : Set V) =
        u '' (N : Set G) := compact_image_span p G V f cf N hc
    exact he ▸ (show (L : Set V) ⊆ (Submodule.span (PadicInt p) (u '' (N : Set G)) : Set V)
      from Submodule.span_mono (Set.image_mono hs))

end B0193
