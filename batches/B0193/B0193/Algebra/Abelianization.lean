module

public import B0193.Algebra.CommutatorPairing
public import Mathlib.Topology.Algebra.Group.Quotient

public section

open scoped commutatorElement

namespace B0193

variable {G V M : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [AddCommGroup M]
  (ρ : G →* Multiplicative V) (k : ρ.ker →* Multiplicative M)
  (hk : ∀ x : ρ.ker, k x = 1 ↔ x.val ∈ (⁅(⊤ : Subgroup G), ρ.ker⁆).topologicalClosure)

variable [CompactSpace G] [TopologicalSpace V] [T2Space V] [TopologicalSpace M] [T2Space M]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem closed_kernel (hρ : Continuous ρ) : IsClosed (ρ.ker : Set G) := by
  let : T2Space (Multiplicative V) := ‹T2Space V›
  exact isClosed_eq hρ (continuous_const (y := 1))

include hk in
theorem abelianization_maps (hρ : Continuous ρ) (hs : Function.Surjective ρ)
    (hc : Continuous k) (ht : Function.Surjective k) :
    ∃ (a : Multiplicative M →* TopologicalAbelianization G)
      (b : TopologicalAbelianization G →* Multiplicative V),
      (∀ x, a (k x) = QuotientGroup.mk x.val) ∧ (∀ x, b (QuotientGroup.mk x) = ρ x) ∧
      Continuous a ∧ Continuous b ∧ (∀ z, b z = 1 ↔ z ∈ a.range) ∧ Function.Surjective b := by
  let D := (commutator G).topologicalClosure
  let q := QuotientGroup.mk' D
  have hd : D ≤ ρ.ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (closed_kernel ρ hρ)
    rw [commutator_def]
    exact Subgroup.commutator_le.mpr fun x _ y _ => commutator_mem_kernel ρ x y
  let b := QuotientGroup.lift D ρ hd
  have hb (x : G) : b (QuotientGroup.mk x) = ρ x := rfl
  have hle : k.ker ≤ (q.comp ρ.ker.subtype).ker := by
    intro x hx
    change x.val ∈ q.ker
    rw [show q.ker = D from QuotientGroup.ker_mk' D]
    exact Subgroup.topologicalClosure_mono
      (Subgroup.commutator_mono le_rfl le_top) ((hk x).mp hx)
  let a := k.liftOfSurjective ht ⟨q.comp ρ.ker.subtype, hle⟩
  have ha (x : ρ.ker) : a (k x) = QuotientGroup.mk x.val :=
    k.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv ht) _ x
  refine ⟨a, b, ha, hb, ?_, ?_, ?_, ?_⟩
  · let : T2Space (Multiplicative M) := ‹T2Space M›
    let : CompactSpace ρ.ker := isCompact_iff_compactSpace.mp (closed_kernel ρ hρ).isCompact
    apply (hc.isClosedMap.isQuotientMap hc ht).continuous_iff.mpr
    simp only [Function.comp_def, ha]
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  · exact (QuotientGroup.isQuotientMap_mk D).continuous_iff.mpr hρ
  · intro z
    constructor
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D z
      intro hx
      exact ⟨k ⟨x, hx⟩, ha _⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨x, rfl⟩ := ht m
      rw [ha, hb]
      exact x.property
  · intro v
    obtain ⟨x, rfl⟩ := hs v
    exact ⟨q x, rfl⟩

end B0193
