module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

namespace B0174

open Finset

noncomputable section

variable {X : Type*} {r : ℕ} (t : Fin r → Equiv.Perm X) (ht : ∀ i j, t i * t j = t j * t i)

def latticeActionHom : (Fin r → Multiplicative ℤ) →* Equiv.Perm X :=
  MonoidHom.noncommPiCoprod (fun i => zpowersHom (Equiv.Perm X) (t i)) fun i j _ x y => by
    simp only [zpowersHom_apply]
    exact Commute.zpow_zpow (ht i j) _ _

def latticeAction (z : Fin r → ℤ) : Equiv.Perm X :=
  latticeActionHom t ht fun i => Multiplicative.ofAdd (z i)

theorem latticeAction_add (z w : Fin r → ℤ) :
    latticeAction t ht (z + w) = latticeAction t ht z * latticeAction t ht w := by
  unfold latticeAction
  rw [← map_mul]
  rfl

theorem latticeAction_zero : latticeAction t ht (0 : Fin r → ℤ) = 1 := by
  unfold latticeAction
  rw [← map_one (latticeActionHom t ht)]
  rfl

theorem latticeAction_comm (z w : Fin r → ℤ) :
    latticeAction t ht z * latticeAction t ht w = latticeAction t ht w * latticeAction t ht z := by
  rw [← latticeAction_add, ← latticeAction_add, add_comm]

theorem latticeAction_add_apply (z w : Fin r → ℤ) (x : X) :
    latticeAction t ht (z + w) x = latticeAction t ht z (latticeAction t ht w x) := by
  rw [latticeAction_add]
  rfl

theorem latticeAction_zero_apply (x : X) : latticeAction t ht 0 x = x := by
  rw [latticeAction_zero]
  rfl

theorem latticeAction_single (i : Fin r) :
    latticeAction t ht (Pi.single i 1) = t i := by
  unfold latticeAction latticeActionHom
  have e : (fun k => Multiplicative.ofAdd ((Pi.single i (1 : ℤ) : Fin r → ℤ) k)) =
      Pi.mulSingle i (Multiplicative.ofAdd 1) := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  rw [e]
  refine (MonoidHom.noncommPiCoprod_mulSingle (N := fun _ : Fin r => Multiplicative ℤ)
    (fun j => zpowersHom (Equiv.Perm X) (t j)) i (Multiplicative.ofAdd 1)).trans ?_
  exact zpow_one _

theorem latticeAction_add_single_apply (z : Fin r → ℤ) (i : Fin r) (x : X) :
    latticeAction t ht (z + Pi.single i 1) x = t i (latticeAction t ht z x) := by
  rw [add_comm, latticeAction_add_apply, latticeAction_single]

theorem latticeAction_neg_apply (z : Fin r → ℤ) (x : X) :
    latticeAction t ht (-z) (latticeAction t ht z x) = x := by
  rw [← latticeAction_add_apply, neg_add_cancel, latticeAction_zero_apply]

theorem latticeAction_eq_iff (z w : Fin r → ℤ) (x : X) :
    latticeAction t ht z x = latticeAction t ht w x ↔ latticeAction t ht (z - w) x = x := by
  constructor
  · intro h
    rw [sub_eq_neg_add, latticeAction_add_apply, h, latticeAction_neg_apply]
  · intro h
    calc latticeAction t ht z x = latticeAction t ht (w + (z - w)) x := by
          rw [add_sub_cancel]
      _ = latticeAction t ht w (latticeAction t ht (z - w) x) := latticeAction_add_apply t ht _ _ x
      _ = latticeAction t ht w x := by rw [h]

def stabilizerLattice (x : X) : AddSubgroup (Fin r → ℤ) where
  carrier := {z | latticeAction t ht z x = x}
  add_mem' := by
    intro z w hz hw
    simp only [Set.mem_ofPred_eq] at hz hw ⊢
    rw [latticeAction_add_apply, hw, hz]
  zero_mem' := latticeAction_zero_apply t ht x
  neg_mem' := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    conv_lhs => rw [← hz]
    exact latticeAction_neg_apply t ht z x

theorem mem_stabilizerLattice (x : X) (z : Fin r → ℤ) :
    z ∈ stabilizerLattice t ht x ↔ latticeAction t ht z x = x := Iff.rfl

theorem stabilizerLattice_full [Finite X] (x : X) (i : Fin r) :
    ∃ m : ℕ, 0 < m ∧ (m : ℤ) • (Pi.single i 1 : Fin r → ℤ) ∈ stabilizerLattice t ht x := by
  refine ⟨orderOf (t i), orderOf_pos (t i), ?_⟩
  rw [mem_stabilizerLattice]
  have h : ∀ n : ℕ, latticeAction t ht ((n : ℤ) • Pi.single i 1) = t i ^ n := by
    intro n
    induction n with
    | zero => simp [latticeAction_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, latticeAction_add, ih, latticeAction_single,
        pow_succ]
  rw [h, pow_orderOf_eq_one]
  rfl

def SameOrbit (x y : X) : Prop := ∃ z, latticeAction t ht z x = y

theorem sameOrbit_equivalence : Equivalence (SameOrbit t ht) where
  refl x := ⟨0, latticeAction_zero_apply t ht x⟩
  symm := by
    rintro x y ⟨z, rfl⟩
    exact ⟨-z, latticeAction_neg_apply t ht z x⟩
  trans := by
    rintro x y w ⟨z, rfl⟩ ⟨z', rfl⟩
    exact ⟨z' + z, latticeAction_add_apply t ht z' z x⟩

def orbitSetoid : Setoid X := ⟨SameOrbit t ht, sameOrbit_equivalence t ht⟩

def orbitBase (x : X) : X := (Quotient.mk (orbitSetoid t ht) x).out

theorem sameOrbit_orbitBase (x : X) : SameOrbit t ht (orbitBase t ht x) x :=
  Quotient.mk_out (s := orbitSetoid t ht) x

theorem orbitBase_eq_of_sameOrbit {x y : X} (h : SameOrbit t ht x y) :
    orbitBase t ht x = orbitBase t ht y := by
  unfold orbitBase
  rw [Quotient.sound (s := orbitSetoid t ht) h]

theorem orbitBase_latticeAction (z : Fin r → ℤ) (x : X) :
    orbitBase t ht (latticeAction t ht z x) = orbitBase t ht x :=
  (orbitBase_eq_of_sameOrbit t ht ⟨z, rfl⟩).symm

theorem orbitBase_orbitBase (x : X) : orbitBase t ht (orbitBase t ht x) = orbitBase t ht x :=
  orbitBase_eq_of_sameOrbit t ht (sameOrbit_orbitBase t ht x)

theorem orbitBase_apply (i : Fin r) (x : X) : orbitBase t ht (t i x) = orbitBase t ht x := by
  rw [← latticeAction_single t ht i]
  exact orbitBase_latticeAction t ht _ x

end

end B0174
