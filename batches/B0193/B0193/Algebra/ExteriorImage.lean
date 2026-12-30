module

public import B0193.Algebra.Abelianization
public import B0193.Algebra.ExteriorPairing
import Mathlib.NumberTheory.Padics.RingHoms

public section

open scoped commutatorElement

namespace B0193

variable {G V M : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [AddCommGroup M]
  (ρ : G →* Multiplicative V) (k : ρ.ker →* Multiplicative M)

variable [CompactSpace G] [T2Space G] [TopologicalSpace V] [T2Space V]
  [TopologicalSpace M] [T2Space M] [IsTopologicalAddGroup M]
  {p : ℕ} [Fact p.Prime] [Module (PadicInt p) M] [ContinuousSMul (PadicInt p) M]

theorem closed_commutator_le (hρ : Continuous ρ) (hc : Continuous k)
    (N : Submodule (PadicInt p) M) (hn : N.FG)
    (h : ∀ x y, commutatorValue ρ k x y ∈ N) (z : ρ.ker)
    (hz : z.val ∈ (commutator G).topologicalClosure) : (k z).toAdd ∈ N := by
  let L : Subgroup ρ.ker :=
    { carrier := {x | (k x).toAdd ∈ N}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change (k (x * y)).toAdd ∈ N
        rw [map_mul k]
        exact N.add_mem hx hy
      inv_mem' := by
        intro x hx
        change (k x⁻¹).toAdd ∈ N
        rw [map_inv k]
        exact N.neg_mem hx }
  let : CompactSpace ρ.ker := isCompact_iff_compactSpace.mp (closed_kernel ρ hρ).isCompact
  have hL : IsClosed (L : Set ρ.ker) :=
    (Submodule.isCompact_of_fg hn).isClosed.preimage (continuous_toAdd.comp hc)
  have he : (commutator G).topologicalClosure ≤ L.map ρ.ker.subtype := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      (hL.isCompact.image continuous_subtype_val).isClosed
    rw [commutator_def]
    exact Subgroup.commutator_le.mpr fun x _ y _ =>
      ⟨⟨⁅x, y⁆, commutator_mem_kernel ρ _ _⟩, h x y, rfl⟩
  obtain ⟨w, hw, hwz⟩ := he hz
  have : w = z := Subtype.ext hwz
  exact this ▸ (show (k w).toAdd ∈ N from hw)

omit [CompactSpace G] [T2Space G] [T2Space M] [IsTopologicalAddGroup M] in
theorem span_le_abelianization_kernel
    (a : Multiplicative M →* TopologicalAbelianization G) (hc : Continuous a)
    (S : Set M) (h : ∀ x ∈ S, a (.ofAdd x) = 1) (m : M)
    (hm : m ∈ Submodule.span (PadicInt p) S) : a (.ofAdd m) = 1 := by
  induction hm using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact a.map_one
  | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, one_mul]
  | smul c x _ hx =>
    let : T1Space (TopologicalAbelianization G) :=
      QuotientGroup.t1Space_iff.mpr (Subgroup.isClosed_topologicalClosure _)
    refine DenseRange.induction_on PadicInt.denseRange_natCast c ?_ ?_
    · exact isClosed_singleton.preimage
        (hc.comp (continuous_ofAdd.comp (continuous_id.smul continuous_const)))
    · intro n
      rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow, hx, one_pow]

end B0193
