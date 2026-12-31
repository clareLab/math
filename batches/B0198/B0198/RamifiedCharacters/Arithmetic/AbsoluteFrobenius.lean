module

public import B0198.RamifiedCharacters.Defs
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Frobenius
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField

theorem frobenius_closed {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (P : Ideal (𝓞 L)) (q : ℕ) (x : 𝓞 L) :
    IsClosed {g : Gal(L/F) | g • x - x ^ q ∈ P} := by
  have h : IsLocallyConstant (fun g : Gal(L/F) => g • x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have cont : Continuous (fun t : Gal(L/F) => g⁻¹ * t) := continuous_const.mul continuous_id
    have mem : g⁻¹ * g ∈ MulAction.stabilizer Gal(L/F) x.val := by
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _
    filter_upwards [cont.continuousAt.preimage_mem_nhds
      ((stabilizer_isOpen_of_isIntegral x.val).mem_nhds mem)] with t ht
    have e : (g⁻¹ * t) • x = x := RingOfIntegers.ext (MulAction.mem_stabilizer_iff.mp ht)
    rw [mul_smul] at e
    exact inv_smul_eq_iff.mp e
  exact isOpen_compl_iff.mp (h {y | y - x ^ q ∉ P})

theorem absolute_frobenius : Statements.AbsoluteFrobenius := by
  classical
  intro F L _ _ _ _ _ p P prime lies
  let G := Gal(L/F)
  let q := Nat.card (𝓞 F ⧸ p.asIdeal)
  let C (s : Finset (𝓞 L)) := ⋂ x ∈ s, {g : G | g • x - x ^ q ∈ P}
  have cl (s) : IsClosed (C s) :=
    isClosed_iInter fun x => isClosed_iInter fun _ => frobenius_closed P q x
  have dec : Antitone C := fun _ _ h _ a =>
    Set.mem_iInter₂.mpr fun x hx => Set.mem_iInter₂.mp a x (h hx)
  have ne (s) : (C s).Nonempty := by
    let W := ⋂ x ∈ s, (MulAction.stabilizer Gal(L/F) x.val : Set G)
    have ow : IsOpen W := isOpen_biInter_finset fun x _ => stabilizer_isOpen_of_isIntegral x.val
    have hw : (1 : G) ∈ W := Set.mem_iInter₂.mpr fun _ _ => Subgroup.one_mem _
    obtain ⟨E, fin, nor, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal F L W).mp
      (ow.mem_nhds hw)
    have : IsGalois F E := ⟨⟩
    have : NumberField E := NumberField.of_module_finite F E
    let Q := P.under (𝓞 E)
    have over : Q.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P Q _
    have : Finite (𝓞 E ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient
      (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q)
    obtain ⟨σ, hs⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(E/F) Q
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
    refine ⟨g, Set.mem_iInter₂.mpr fun x hx => ?_⟩
    have he : x.val ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E]
      exact (mem_fixedField_iff _ _).mpr fun t ht =>
        MulAction.mem_stabilizer_iff.mp (Set.mem_iInter₂.mp (sub ht) x hx)
    let y : 𝓞 E := ⟨⟨x.val, he⟩, (isIntegral_algebraMap_iff (B := L)).mp x.property⟩
    have hy : AlgEquiv.restrictNormalHom E g • y - y ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ∈ Q :=
      hs y
    rw [← Ideal.over_def Q p.asIdeal, Ideal.mem_under, map_sub, map_pow] at hy
    have e : algebraMap (𝓞 E) (𝓞 L) (AlgEquiv.restrictNormalHom E g • y) = g • x :=
      RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply E g y.val)
    rw [e] at hy
    exact hy
  obtain ⟨φ, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C (fun s t => ⟨s ∪ t, dec Finset.subset_union_left, dec Finset.subset_union_right⟩)
    ne (fun i => (cl i).isCompact) cl
  exact ⟨φ, fun x => Set.mem_iInter₂.mp (Set.mem_iInter.mp h {x}) x (by simp)⟩

end B0198.RamifiedCharacters
