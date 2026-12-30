module

public import B0193.Statements.Main
import Mathlib.NumberTheory.Padics.RingHoms

public section

open scoped commutatorElement

namespace B0193

theorem closed_coinvariants : Statements.ClosedCoinvariants := by
  intro p hp G X _ _ _ _ _ _ _ _ _ _ N hN e he
  let D := conjugationDifferences p e
  have hd : IsClosed (D : Set X) := Submodule.isClosed_topologicalClosure _
  have ht : T2Space (X ⧸ D) := inferInstance
  let : CompactSpace (Multiplicative X) := ‹CompactSpace X›
  let : CompactSpace N := e.surjective.compactSpace he
  let k := D.mkQ.toAddMonoidHom.toMultiplicative.comp e.symm.toMonoidHom
  have hk (x : Multiplicative X) : k (e x) = .ofAdd (D.mkQ x.toAdd) := by
    change Multiplicative.ofAdd (D.mkQ (e.symm (e x)).toAdd) = _
    rw [e.symm_apply_apply]
  have hc : Continuous k := by
    apply (he.isClosedMap.isQuotientMap he e.surjective).continuous_iff.mpr
    simp only [Function.comp_def, hk]
    exact continuous_ofAdd.comp (D.continuous_mkQ.comp continuous_toAdd)
  refine ⟨ht, k, fun x => hk _, hc, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := D.mkQ_surjective y.toAdd
    exact ⟨e (.ofAdd x), (hk _).trans (congrArg Multiplicative.ofAdd hx)⟩
  let C := (⁅(⊤ : Subgroup G), N⁆).topologicalClosure
  have hC : IsClosed (C : Set G) := Subgroup.isClosed_topologicalClosure _
  have hmem (x : X) : k (e (.ofAdd x)) = 1 ↔ x ∈ D := by
    rw [hk]
    change D.mkQ x = 0 ↔ _
    exact Submodule.Quotient.mk_eq_zero D
  intro z
  constructor
  · obtain ⟨u, rfl⟩ := e.surjective z
    intro hu
    have hu' := (hmem u.toAdd).mp hu
    let f := N.subtype.comp e.toMonoidHom
    have cf : Continuous f := continuous_subtype_val.comp he
    change f (.ofAdd u.toAdd) ∈ C
    let S : Set X := {x | ∃ (g : G) (y : N), (e (.ofAdd x)).val = ⁅g, y.val⁆}
    have hd' : closure (Submodule.span (PadicInt p) S : Set X) ⊆
        {x | f (.ofAdd x) ∈ C} := by
      refine closure_minimal ?_ (hC.preimage (cf.comp continuous_ofAdd))
      intro x hx
      change f (.ofAdd x) ∈ C
      change x ∈ Submodule.span (PadicInt p) S at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, y, hxy⟩ := hx
        change (e (.ofAdd x)).val ∈ C
        rw [hxy]
        exact Subgroup.le_topologicalClosure _
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) y.property)
      | zero => exact f.map_one.symm ▸ C.one_mem
      | add x y _ _ hx hy =>
        rw [ofAdd_add, map_mul]
        exact C.mul_mem hx hy
      | smul c x _ hx =>
        refine DenseRange.induction_on PadicInt.denseRange_natCast c ?_ ?_
        · exact hC.preimage
            (cf.comp (continuous_ofAdd.comp (continuous_id.smul continuous_const)))
        · intro n
          rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow]
          exact C.pow_mem hx n
    exact hd' hu'
  · intro hz
    let : T2Space (Multiplicative (X ⧸ D)) := ht
    have hker : IsClosed (k.ker : Set N) := isClosed_eq hc (continuous_const (y := 1))
    have hle : C ≤ k.ker.map N.subtype := by
      refine Subgroup.topologicalClosure_minimal _ ?_
        (hker.isCompact.image continuous_subtype_val).isClosed
      refine Subgroup.commutator_le.mpr fun g hg y hy => ?_
      let w : N := ⟨⁅g, y⁆, Subgroup.commutator_le_right ⊤ N
        (Subgroup.commutator_mem_commutator hg hy)⟩
      refine ⟨w, ?_, rfl⟩
      have hw : e (.ofAdd (e.symm w).toAdd) = w := e.apply_symm_apply _
      change k w = 1
      rw [← hw, hmem]
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨g, ⟨y, hy⟩, congrArg Subtype.val hw⟩)
    obtain ⟨w, hw, hwz⟩ := hle hz
    exact (show w = z from Subtype.ext hwz) ▸ (show k w = 1 from hw)

end B0193
