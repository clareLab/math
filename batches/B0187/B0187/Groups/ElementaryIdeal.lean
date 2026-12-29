module

public import B0187.Groups.Projective
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace B0187

noncomputable section

open GroupApproximation
open scoped commutatorElement

variable {R S : Type*} [Ring R] [Group S]

def transvection (i j : Fin 5) (h : i ≠ j) (r : R) : ElementaryGroup 5 R :=
  ⟨elementaryUnit i j h r, elementaryUnit_mem _ _ _ _⟩

theorem transvection_add (i j : Fin 5) (h : i ≠ j) (a b : R) :
    transvection i j h (a + b) = transvection i j h a * transvection i j h b :=
  Subtype.ext (elementaryUnit_mul i j h a b).symm

theorem transvection_zero (i j : Fin 5) (h : i ≠ j) : transvection i j h (0 : R) = 1 :=
  Subtype.ext (elementaryUnit_zero i j h)

theorem transvection_mul (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    transvection i k hik (a * b) = ⁅transvection i j hij a, transvection j k hjk b⁆ :=
  Subtype.ext (elementaryUnit_commutator i j k hij hjk hik a b).symm

variable (φ : ElementaryGroup 5 R →* S)

def elementaryIdeal : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r | ∀ i j h, φ (transvection i j h r) = 1}
    (fun i j h => by rw [transvection_zero, map_one])
    (fun {x y} hx hy i j h => by rw [transvection_add, map_mul, hx i j h, hy i j h, one_mul])
    (fun {x} hx i j h => by
      have he := congrArg φ (transvection_add i j h x (-x))
      rwa [add_neg_cancel, transvection_zero, map_one, map_mul, hx i j h, one_mul, eq_comm] at he)
    (fun {x y} hy i j h => by
      obtain ⟨k, hi, hj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
      rw [transvection_mul i k j hi.symm hj h, map_commutatorElement, hy k j hj,
        commutatorElement_one_right])
    (fun {x y} hx i j h => by
      obtain ⟨k, hi, hj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
      rw [transvection_mul i k j hi.symm hj h, map_commutatorElement, hx i k hi.symm,
        commutatorElement_one_left])

theorem mem_elementaryIdeal (x : R) :
    x ∈ elementaryIdeal φ ↔ ∀ i j h, φ (transvection i j h x) = 1 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

theorem transvection_row {x : R} {i j : Fin 5} {h : i ≠ j}
    (he : φ (transvection i j h x) = 1) (k : Fin 5) (hk : k ≠ j) :
    φ (transvection k j hk x) = 1 := by
  by_cases hi : k = i
  · subst k
    exact he
  rw [← one_mul x, transvection_mul k i j hi h hk, map_commutatorElement, he,
    commutatorElement_one_right]

theorem transvection_column {x : R} {i j : Fin 5} {h : i ≠ j}
    (he : φ (transvection i j h x) = 1) (k : Fin 5) (hk : i ≠ k) :
    φ (transvection i k hk x) = 1 := by
  by_cases hj : j = k
  · subst k
    exact he
  rw [← mul_one x, transvection_mul i j k h hj hk, map_commutatorElement, he,
    commutatorElement_one_left]

theorem mem_elementaryIdeal_of_transvection {x : R} {i j : Fin 5} {h : i ≠ j}
    (he : φ (transvection i j h x) = 1) : x ∈ elementaryIdeal φ := by
  apply (mem_elementaryIdeal φ x).mpr
  intro a b hab
  obtain ⟨k, hk, hk'⟩ := Fin.exists_ne_and_ne_of_two_lt a i (by decide)
  exact transvection_column φ (transvection_row φ (transvection_column φ he k hk'.symm)
    a hk.symm) b hab

theorem trivial_of_transvection [IsSimpleRing R] {x : R} (hx : x ≠ 0) {i j : Fin 5} {h : i ≠ j}
    (he : φ (transvection i j h x) = 1) (g : ElementaryGroup 5 R) : φ g = 1 := by
  have ht := (TwoSidedIdeal.one_mem_iff _).mp
    (IsSimpleRing.one_mem_of_ne_zero_mem _ hx (mem_elementaryIdeal_of_transvection φ he))
  have hl : elementaryGroup (Fin 5) R ≤ φ.ker.map (elementaryGroup (Fin 5) R).subtype := by
    change Subgroup.closure {z | ∃ (i j : Fin 5) (h : i ≠ j) (a : R),
      elementaryUnit i j h a = z} ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨p, q, hpq, y, rfl⟩
    have hy : y ∈ elementaryIdeal φ := by rw [ht]; exact Set.mem_univ _
    exact ⟨transvection p q hpq y, (mem_elementaryIdeal φ y).mp hy p q hpq, rfl⟩
  obtain ⟨z, hz, heq⟩ := hl g.property
  exact (show z = g from Subtype.ext heq) ▸ (show φ z = 1 from hz)

end

end B0187
