module

public import B0193.Algebra.AbelianProPLift
public import B0193.Algebra.AbelianProPMap
public import B0193.Algebra.CoinvariantRank
public import B0193.Algebra.AdditiveSeparation
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

open Submodule

theorem abelian_relation_kernel : Statements.AbelianRelationKernel := by
  intro p hp G _ _ _ _ S T h W Y w
  let N := abelianProPKernel p S
  let U := abelianProPKernel p T
  let q := QuotientGroup.mk' N
  obtain ⟨_, _, _, hs, he⟩ := abelian_pro_p_quotient p G S
  obtain ⟨_, ht, _, hy, _⟩ := abelian_pro_p_quotient p G T
  let : TotallySeparatedSpace (G ⧸ N) := hs
  let : TotallySeparatedSpace (G ⧸ U) := hy
  let : CompactSpace W := inferInstanceAs (CompactSpace (G ⧸ N))
  let : T2Space W := inferInstanceAs (T2Space (G ⧸ N))
  let : TotallyDisconnectedSpace W := inferInstanceAs (TotallyDisconnectedSpace (G ⧸ N))
  let : T2Space Y := inferInstanceAs (T2Space (G ⧸ U))
  have cw : Continuous w := continuous_ofMul.comp QuotientGroup.continuous_mk
  have sw : Function.Surjective w := Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective N)
  have ex (L : AddSubgroup W) (ho : IsOpen (L : Set W)) :
      ∃ k : ℕ, ∀ x : W, p ^ k • x ∈ L := by
    obtain ⟨k, hk⟩ := he _ (ho.preimage cw) (by
      intro x hx
      change Additive.ofMul (q x) ∈ L
      rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
      exact L.zero_mem)
    refine ⟨k, fun x => ?_⟩
    obtain ⟨g, rfl⟩ := sw x
    have hu : Additive.ofMul (q (g ^ p ^ k)) ∈ L := hk g
    rw [map_pow, ofMul_pow] at hu
    exact hu
  obtain ⟨μ, cμ, uμ⟩ := (padic_scalars p W).mpr ex
  let : Module (PadicInt p) W := μ
  let : ContinuousSMul (PadicInt p) W := cμ
  refine ⟨μ, ⟨cμ, ?_⟩, fun ν hν => uμ ν hν.1⟩
  intro ν cν
  let : Module (PadicInt p) Y := ν
  let : ContinuousSMul (PadicInt p) Y := cν
  obtain ⟨a, ⟨ca, ha⟩, _⟩ := (abelian_pro_p_map p G G S T (MonoidHom.id G)
    continuous_id (fun _ hx => h hx)).2
  obtain ⟨f, cf, hf⟩ := linear_of_continuous p (M := W) (W := Y) a ca
  have hf' (x : G) : f (w x) = .ofMul (QuotientGroup.mk x) :=
    (hf _).trans (congrArg Additive.ofMul (ha x))
  refine ⟨f, cf, ?_, hf', ?_⟩
  · intro y
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective U y.toMul
    exact ⟨w g, (hf' g).trans (congrArg Additive.ofMul hg)⟩
  suffices LinearMap.ker f = (span (PadicInt p) (w '' T)).topologicalClosure from
    congrArg (fun L : Submodule (PadicInt p) W => (L : Set W)) this
  apply le_antisymm
  · let D := (span (PadicInt p) (w '' T)).topologicalClosure
    have hd : IsClosed (D : Set W) := Submodule.isClosed_topologicalClosure _
    let : TotallySeparatedSpace (W ⧸ D) := additive_separation W D.toAddSubgroup hd
    let : CompactSpace (W ⧸ D) := D.mkQ_surjective.compactSpace D.continuous_mkQ
    let b := D.mkQ.toAddMonoidHom.toMultiplicative.comp q
    have cb : Continuous b := continuous_ofAdd.comp (D.continuous_mkQ.comp cw)
    have hb : T ⊆ b.ker := fun x hx =>
      congrArg Multiplicative.ofAdd ((Submodule.Quotient.mk_eq_zero D).mpr
        (le_topologicalClosure _ (subset_span (Set.mem_image_of_mem w hx))))
    obtain ⟨z, ⟨_, hz⟩, _⟩ := (abelian_pro_p_lift p G T (W ⧸ D) b cb).mp hb
    intro x hx
    obtain ⟨g, rfl⟩ := sw x
    have hg : (QuotientGroup.mk g : G ⧸ U) = 1 :=
      congrArg Additive.toMul ((hf' g).symm.trans (LinearMap.mem_ker.mp hx))
    apply (Submodule.Quotient.mk_eq_zero D).mp
    apply Multiplicative.ofAdd.injective
    change b g = 1
    rw [← hz, MonoidHom.comp_apply, QuotientGroup.mk'_apply, hg, map_one]
  · apply Submodule.topologicalClosure_minimal _ _ (isClosed_eq cf continuous_const)
    apply span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change f (w x) = 0
    rw [hf', (QuotientGroup.eq_one_iff _).mpr (ht hx), ofMul_one]

end B0193
