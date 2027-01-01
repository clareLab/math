module

public import B0198.RamifiedCharacters.Arithmetic.ConjugatePrime
import B0198.RamifiedCharacters.Arithmetic.DecompositionByFrobenius
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField
open scoped Pointwise

theorem absolute_prime_conjugacy : Statements.AbsolutePrimeConjugacy := by
  classical
  intro F L _ _ _ _ _ p P Q hp lp hq lq
  let G := Gal(L/F)
  let C (s : Finset (𝓞 L)) := ⋂ x ∈ s, {g : G | g⁻¹ • x ∈ P ↔ x ∈ Q}
  have cl (s) : IsClosed (C s) := by
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact (integral_orbit_closed (F := F) x {y | y ∈ P ↔ x ∈ Q}).preimage continuous_inv
  have dec : Antitone C := fun _ _ h _ a =>
    Set.mem_iInter₂.mpr fun x hx => Set.mem_iInter₂.mp a x (h hx)
  have ne (s) : (C s).Nonempty := by
    let W := ⋂ x ∈ s, (MulAction.stabilizer G x.val : Set G)
    have ow : IsOpen W := isOpen_biInter_finset fun x _ => stabilizer_isOpen_of_isIntegral x.val
    have hw : (1 : G) ∈ W := Set.mem_iInter₂.mpr fun _ _ => Subgroup.one_mem _
    obtain ⟨E, fin, sub⟩ := (krullTopology_mem_nhds_one_iff F L W).mp (ow.mem_nhds hw)
    have : NumberField E := NumberField.of_module_finite F E
    have over := Ideal.LiesOver.tower_bot Q (Q.under (𝓞 E)) p.asIdeal
    let q : PrimeIdeal E := ⟨Q.under (𝓞 E), inferInstance,
      Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
    obtain ⟨g, hg⟩ := conjugate_prime F L E p q P over hp lp
    refine ⟨g, Set.mem_iInter₂.mpr fun x hx => ?_⟩
    have he : x.val ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E]
      exact (mem_fixedField_iff _ _).mpr fun t ht =>
        MulAction.mem_stabilizer_iff.mp (Set.mem_iInter₂.mp (sub ht) x hx)
    let y : 𝓞 E := ⟨⟨x.val, he⟩, (isIntegral_algebraMap_iff (B := L)).mp x.property⟩
    change g⁻¹ • x ∈ P ↔ x ∈ Q
    rw [← Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact (Ideal.mem_of_liesOver (g • P) q.asIdeal y).symm
  obtain ⟨g, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C (fun s t => ⟨s ∪ t, dec Finset.subset_union_left, dec Finset.subset_union_right⟩)
    ne (fun i => (cl i).isCompact) cl
  refine ⟨g, ?_⟩
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact Set.mem_iInter₂.mp (Set.mem_iInter.mp h {x}) x (by simp)

end B0198.RamifiedCharacters
