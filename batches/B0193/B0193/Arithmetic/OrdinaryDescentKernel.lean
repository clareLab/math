module

public import B0193.Arithmetic.RelativeInertiaImage
public import B0193.Arithmetic.RelativeInertiaAction
public import B0193.Arithmetic.LatticeRamification
public import B0193.Algebra.InertiaIntersectionRank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Separation.Connected

public section

open scoped Pointwise

namespace B0193

open Submodule

private theorem finite_sum_rank {R W ι : Type} [CommRing R] [IsDomain R]
    [AddCommGroup W] [Module R W] [Fintype ι] (L : ι → Submodule R W)
    [∀ i, Module.Finite R (L i)] [∀ i, Module.Free R (L i)] :
    (iSup L).FG ∧ Module.finrank R ↥(iSup L) ≤ ∑ i, Module.finrank R (L i) := by
  classical
  let V := fun i => ↥(L i)
  let a := fun i => (L i).subtype
  let f := LinearMap.lsum R V R a
  have he : iSup L = f.range := by
    apply le_antisymm
    · refine iSup_le fun i x hx => ?_
      exact ⟨Pi.single i (⟨x, hx⟩ : V i), LinearMap.lsum_piSingle R V R a i _⟩
    · rintro _ ⟨v, rfl⟩
      change (∑ i, (a i).comp (LinearMap.proj i)) v ∈ iSup L
      rw [LinearMap.sum_apply]
      exact sum_mem_iSup fun i => (v i).property
  rw [he, ← Module.finrank_pi_fintype R (M := V)]
  exact ⟨fg_range f, f.finrank_range_le⟩

theorem ordinary_descent_kernel : Statements.OrdinaryDescentKernel := by
  intro p d hp K Ω _ _ _ _ _ π cπ D _ _ _ _ δ cδ ℓ J cJ hJ G ι _ P hP hQ W Y w
  let S := relativeRelations π J
  let T := J.subtype ⁻¹' ordinaryRelations K Ω
  let N := abelianProPKernel p S
  let q := QuotientGroup.mk' N
  let : CompactSpace J := isCompact_iff_compactSpace.mp cJ.isCompact
  let : TotallySeparatedSpace (J ⧸ N) := (abelian_pro_p_quotient p J S).2.2.2.1
  let : T2Space W := inferInstanceAs (T2Space (J ⧸ N))
  obtain ⟨μ, ⟨cμ, hμ⟩, _⟩ := abelian_relation_kernel p J S T (fun _ hx => hx.2)
  let : Module (PadicInt p) W := μ
  let : ContinuousSMul (PadicInt p) W := cμ
  let I := fun i => (P i).inertia G
  let L := fun i => span (PadicInt p) (w '' {x : J | x.val ∈ I i})
  have he (i : ι) : Nonempty (L i ≃ₗ[PadicInt p] latticeImage π (I i ⊓ J)) := by
    obtain ⟨e, _⟩ := (relative_inertia_image p d K Ω π cπ J cJ μ cμ (P i) (hP i).1).2
    exact ⟨e⟩
  let : ∀ i, Module.Free (PadicInt p) (L i) :=
    fun i => Module.Free.of_equiv (he i).some.symm
  let : ∀ i, Module.Finite (PadicInt p) (L i) :=
    fun i => Module.Finite.equiv (he i).some.symm
  obtain ⟨hfg, hr⟩ := finite_sum_rank L
  have hspan : span (PadicInt p) (w '' T) = iSup L := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      by_cases hz : π x.val = 1
      · have hxN : x ∈ N := Subgroup.mem_iInf.mpr fun i => i.property.2.2.1 ⟨hz, hx⟩
        have hw : w x = 0 := congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr hxN)
        rw [hw]
        exact zero_mem _
      have hf : x.val ∈ finiteInertia K Ω := Or.resolve_right hx fun h =>
        hz ((real_splitting K Ω x.val h).2 _ π)
      obtain ⟨Q, hmax, hi⟩ := hf
      have hI : x.val ∈ Q.inertia G := Ideal.mem_inertia.mpr hi
      have hn : (Q.inertia G).map π ≠ ⊥ := by
        intro h
        have hm : π x.val ∈ (Q.inertia G).map π := ⟨_, hI, rfl⟩
        rw [h] at hm
        exact hz hm
      have hm : (p : integralClosure ℤ Ω) ∈ Q := by
        by_contra h
        exact hn (lattice_ramification p d K Ω π cπ Q h)
      obtain ⟨i, j, hj⟩ := hQ Q hmax hm hn
      have hu : (j * x * j⁻¹).val ∈ I i := by
        unfold I
        rw [hj, Ideal.inertia_smul]
        exact ⟨x.val, hI, rfl⟩
      have hw : q (j * x * j⁻¹) = q x := by
        rw [map_mul, map_mul, map_inv, mul_comm (q j), mul_inv_cancel_right]
      exact le_iSup L i (subset_span ⟨_, hu, congrArg Additive.ofMul hw⟩)
    · apply iSup_le
      intro i
      let : (P i).IsMaximal := (hP i).1
      exact span_mono (Set.image_mono fun _ hx =>
        Or.inl ((absolute_inertia K Ω (P i)).2.2.2 hx))
  refine ⟨μ, cμ, ?_⟩
  intro ν cν
  let : Module (PadicInt p) Y := ν
  obtain ⟨f, cf, sf, hf, hk⟩ := hμ ν cν
  have hker : LinearMap.ker f = iSup L := by
    rw [hspan, (Submodule.isCompact_of_fg hfg).isClosed.closure_eq] at hk
    exact SetLike.coe_injective hk
  refine ⟨f, cf, sf, hf, hker, ?_, ?_⟩
  · rw [hker, Module.Finite.iff_fg]
    exact hfg
  rw [hker]
  refine hr.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [(he i).some.finrank_eq]
  let : (P i).IsMaximal := (hP i).1
  have h := inertia_intersection_rank p d G D π cπ ℓ δ cδ (I i) J
    (absolute_inertia K Ω (P i)).1 hJ (hP i).2.2
  exact le_of_eq (Nat.eq_sub_of_add_eq h)

end B0193
