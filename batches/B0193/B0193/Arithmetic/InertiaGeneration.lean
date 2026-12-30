module

public import B0193.Algebra.PrimeCharacterSeparation
public import B0193.Arithmetic.UnramifiedOpenSubgroups
public import B0193.Algebra.CompactNakayama
import Mathlib.Topology.Algebra.Ring.Compact

public section

open Submodule
open scoped Pointwise

namespace B0193

private theorem open_of_inertia {p : ℕ} [Fact p.Prime] {K Ω M : Type}
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M]
    (f : (Ω ≃ₐ[K] Ω) →* Multiplicative M) (cf : Continuous f) (sf : Function.Surjective f)
    (H : AddSubgroup M) (hc : IsClosed (H : Set M)) (hm : ∀ x : M, p • x ∈ H)
    (hi : ∀ g ∈ finiteInertia K Ω, (f g).toAdd ∈ H) : IsOpen (H : Set M) := by
  let G := Ω ≃ₐ[K] Ω
  let S := {V : Subgroup G | IsOpen (V : Set G) ∧ V.Normal ∧ V.index ≤ p ∧
    finiteInertia K Ω ⊆ V}
  have : Finite S := unramified_open_subgroups K Ω p
  let U := ⨅ V : S, V.val
  have ho : IsOpen (U : Set G) := by
    rw [show (U : Set G) = ⋂ V : S, (V.val : Set G) from Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun V => V.property.1
  let a := fun g => (f g).toAdd
  have ca : Continuous a := continuous_toAdd.comp cf
  have sa : Function.Surjective a := Multiplicative.toAdd.surjective.comp sf
  rw [← (ca.isClosedMap.isQuotientMap ca sa).isCoinducing.isOpen_preimage]
  apply Subgroup.isOpen_mono (H₁ := U) (H₂ := H.toSubgroup.comap f) _ ho
  intro g hg
  change a g ∈ H
  by_contra hn
  obtain ⟨χ, hχ, hle, hx⟩ := prime_character_separation p M H hc hm _ hn
  let b := χ.toMultiplicative.comp f
  have hb : b.ker.index ≤ p := by
    rw [Subgroup.index_ker]
    refine (Nat.card_le_card_of_injective Subtype.val
      (Subtype.val_injective (p := fun y => y ∈ b.range))).trans ?_
    change Nat.card (ZMod p) ≤ p
    exact (Nat.card_zmod p).le
  let V : S := ⟨b.ker, hχ.preimage ca, inferInstance, hb, fun y hy => hle (hi y hy)⟩
  have hz : χ (a g) = 0 := Subgroup.mem_iInf.mp hg V
  exact one_ne_zero (hx.symm.trans hz)

theorem inertia_generation : Statements.InertiaGeneration := by
  intro p hp K Ω M _ _ _ _ _ _ _ _ _ _ _ _ _ f cf sf D hd hi
  let R := PadicInt p
  let B := multiples p R M
  let H := D ⊔ B
  have hc : IsClosed (H : Set M) := by
    have he : (H : Set M) = (fun z : M × M => z.1 + (p : R) • z.2) ''
        ((D : Set M) ×ˢ Set.univ) := by
      ext x
      simp only [H, B, SetLike.mem_coe, mem_sup, multiples, ideal_span_singleton_smul,
        mem_smul_pointwise_iff_exists, mem_top, true_and, Set.mem_image, Prod.exists,
        Set.mem_prod, Set.mem_univ, and_true]
      constructor
      · rintro ⟨a, ha, _, ⟨y, rfl⟩, rfl⟩
        exact ⟨a, y, ha, rfl⟩
      · rintro ⟨a, y, ha, rfl⟩
        exact ⟨a, ha, _, ⟨y, rfl⟩, rfl⟩
    rw [he]
    exact (((isCompact_of_fg hd).prod isCompact_univ).image
      (continuous_fst.add (continuous_const.smul continuous_snd))).isClosed
  have ho : IsOpen (H : Set M) := by
    refine open_of_inertia (p := p) f cf sf H.toAddSubgroup hc ?_
      (fun g hg => mem_sup_left (hi g hg))
    intro x
    change p • x ∈ H
    rw [← Nat.cast_smul_eq_nsmul R]
    exact mem_sup_right (smul_mem_smul (Ideal.mem_span_singleton_self _) mem_top)
  have : Finite (M ⧸ H) := AddSubgroup.quotient_finite_of_isOpen H.toAddSubgroup ho
  choose v hv using H.mkQ_surjective
  let L := span R (Set.range v)
  have hl : H ⊔ L = ⊤ := by
    rw [← map_mkQ_eq_top, show L = span R (Set.range v) from rfl, map_span,
      ← Set.range_comp, show H.mkQ ∘ v = id from funext hv, Set.range_id, span_univ]
  have hj : (p : R) ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    exact PadicInt.p_nonunit
  have hb : B ≤ Ring.jacobson R • (⊤ : Submodule R M) :=
    smul_mono ((Ring.jacobson R).span_singleton_le_iff_mem.mpr hj) le_rfl
  obtain ⟨s, hs⟩ := hd.sup (show L.FG from fg_span (Set.finite_range v))
  refine ⟨s, compact_generation R M s ?_⟩
  rw [hs, sup_right_comm]
  exact top_unique (hl.ge.trans (sup_le_sup_right (sup_le_sup_left hb D) L))

end B0193
