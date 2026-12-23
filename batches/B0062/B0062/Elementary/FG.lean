-- Modified for clarelab/math batch B0062: contains a lemma adapted from elementaryGroup_fg in
-- lean/HNS/PropT.lean of peterburton1728/hyperlinear-not-sofic (Apache-2.0), commit
-- 5aab82506f6a044e7034a625f7701a721e1283b5, generalised from three to n ≥ 3 coordinates;
-- see NOTICE.
module

public import B0062.Elementary.Basic
public import GroupApproximation.PropertyT.FinitelyGeneratedRing
public import Mathlib.RingTheory.FiniteType

@[expose] public section

namespace B0062

open Statements GroupApproximation

open scoped commutatorElement

section

variable {R : Type*} [Ring R]

def elementaryCoefficients (n : ℕ) (hn : 3 ≤ n) (H : Subgroup (Matrix (Fin n) (Fin n) R)ˣ)
    (hunit : ∀ (i j : Fin n) (h : i ≠ j), elementaryUnit i j h (1 : R) ∈ H) : Subring R where
  carrier := {a | ∀ (i j : Fin n) (h : i ≠ j), elementaryUnit i j h a ∈ H}
  add_mem' := by
    intro a b ha hb i j hij
    rw [← elementaryUnit_mul]
    exact H.mul_mem (ha i j hij) (hb i j hij)
  mul_mem' := by
    intro a b ha hb i j hij
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
    have hc : ⁅elementaryUnit i k hki.symm a, elementaryUnit k j hkj b⁆ ∈ H := by
      rw [commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem (ha i k hki.symm) (hb k j hkj))
        (H.inv_mem (ha i k hki.symm))) (H.inv_mem (hb k j hkj))
    rw [elementaryUnit_commutator i k j hki.symm hkj hij a b] at hc
    exact hc
  one_mem' := hunit
  zero_mem' := by
    intro i j hij
    simpa only [elementaryUnit_zero] using H.one_mem
  neg_mem' := by
    intro a ha i j hij
    have h1 := elementaryUnit_mul i j hij a (-a)
    rw [add_neg_cancel, elementaryUnit_zero] at h1
    rw [eq_inv_of_mul_eq_one_right h1]
    exact H.inv_mem (ha i j hij)

theorem elementaryGroup_fg (hR : IsFinitelyGeneratedRing R) {n : ℕ} (hn : 3 ≤ n) :
    Group.FG (elementaryGroup (Fin n) R) := by
  classical
  obtain ⟨s, hs⟩ := hR
  have hgen : ∀ (i j : Fin n) (h : i ≠ j) (a : R), a ∈ insert 1 s →
      elementaryUnit i j h a ∈ Subgroup.closure
        ((finiteElementaryGenerators n s : Finset (Matrix (Fin n) (Fin n) R)ˣ) :
          Set (Matrix (Fin n) (Fin n) R)ˣ) :=
    fun i j h a ha => Subgroup.subset_closure (Finset.mem_coe.mpr
      ((mem_finiteElementaryGenerators n s _).mpr ⟨i, j, h, a, ha, rfl⟩))
  have htop : (⊤ : Subring R) ≤ elementaryCoefficients n hn _
      (fun i j h => hgen i j h 1 (Finset.mem_insert_self 1 s)) := by
    rw [← hs, Subring.closure_le]
    intro a ha i j h
    exact hgen i j h a (Finset.mem_insert_of_mem (Finset.mem_coe.mp ha))
  have heq : elementaryGroup (Fin n) R = Subgroup.closure
      ((finiteElementaryGenerators n s : Finset (Matrix (Fin n) (Fin n) R)ˣ) :
        Set (Matrix (Fin n) (Fin n) R)ˣ) := by
    apply le_antisymm
    · rw [elementaryGroup, Subgroup.closure_le]
      rintro _ ⟨i, j, h, a, rfl⟩
      exact htop (Subring.mem_top a) i j h
    · rw [Subgroup.closure_le]
      intro z hz
      obtain ⟨i, j, h, a, -, rfl⟩ :=
        (mem_finiteElementaryGenerators n s z).mp (Finset.mem_coe.mp hz)
      exact elementaryUnit_mem i j h a
  rw [heq]
  infer_instance

end

theorem isFinitelyGeneratedRing_int (G : Type*) [Group G] (h : Group.FG G) :
    IsFinitelyGeneratedRing (MonoidAlgebra ℤ G) := by
  have : Monoid.FG G := h
  rw [isFinitelyGeneratedRing_iff_finiteType_int]
  convert MonoidAlgebra.finiteType_of_fg (R := ℤ) (M := G)
  exact Subsingleton.elim _ _

theorem isFinitelyGeneratedRing_zmod (ℓ : ℕ) (G : Type*) [Group G] (h : Group.FG G) :
    IsFinitelyGeneratedRing (MonoidAlgebra (ZMod ℓ) G) := by
  have : Monoid.FG G := h
  rw [isFinitelyGeneratedRing_iff_finiteType_zmod ℓ]
  convert MonoidAlgebra.finiteType_of_fg (R := ZMod ℓ) (M := G)

end B0062
