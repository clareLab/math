module

public import B0199.Moment.Means.ResidueFinite
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0199.Moment B0199.Cyclic Finset

variable (D : Datum) (T : Set (SpaceP D.p D.n))

def residueRep : Residue D T 1 → Lat D T :=
  Function.surjInv (Submodule.Quotient.mk_surjective (lamLat D T 1))

theorem residueRep_spec (c : Residue D T 1) :
    (Submodule.Quotient.mk (residueRep D T c) : Residue D T 1) = c :=
  Function.surjInv_eq (Submodule.Quotient.mk_surjective (lamLat D T 1)) c

def digitSum (k : ℕ) (c : Fin k → Residue D T 1) : Lat D T :=
  ∑ i : Fin k, (latLam D T ^ (i : ℕ)) (residueRep D T (c i))

theorem lamLat_zero : lamLat D T 0 = ⊤ := by
  rw [lamLat, pow_zero]
  exact LinearMap.range_id

theorem exists_digits (k : ℕ) : ∀ y : Lat D T, ∃ c : Fin k → Residue D T 1,
    y - digitSum D T k c ∈ lamLat D T k := by
  induction k with
  | zero =>
    intro y
    refine ⟨Fin.elim0, ?_⟩
    rw [lamLat_zero]
    exact Submodule.mem_top
  | succ k ih =>
    intro y
    set c₀ : Residue D T 1 := Submodule.Quotient.mk y
    have h₀ : y - residueRep D T c₀ ∈ lamLat D T 1 := by
      rw [← Submodule.Quotient.eq, residueRep_spec]
    obtain ⟨y', hy'⟩ : ∃ y', latLam D T y' = y - residueRep D T c₀ := by
      obtain ⟨y', hy'⟩ := h₀
      exact ⟨y', by rw [← hy', pow_one]⟩
    obtain ⟨c', hc'⟩ := ih y'
    obtain ⟨z, hz⟩ := hc'
    refine ⟨Fin.cons c₀ c', ⟨z, ?_⟩⟩
    have hsum : digitSum D T (k + 1) (Fin.cons c₀ c') =
        residueRep D T c₀ + latLam D T (digitSum D T k c') := by
      unfold digitSum
      rw [Fin.sum_univ_succ, map_sum]
      congr 1
      simp [pow_succ', mul_apply_eq_comp]
    rw [hsum, pow_succ', mul_apply_eq_comp, hz, map_sub, hy']
    abel

theorem digits_surjective (k : ℕ) :
    Function.Surjective fun c : Fin k → Residue D T 1 =>
      (Submodule.Quotient.mk (digitSum D T k c) : Residue D T k) := by
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc⟩ := exists_digits D T k y
  exact ⟨c, (Submodule.Quotient.eq _).mpr (by
    rw [← neg_mem_iff, neg_sub]
    exact hc)⟩

theorem residue_finite_of (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ) :
    Finite (Residue D T k) := by
  have := residue_finite D T hT
  exact Finite.of_surjective _ (digits_surjective D T k)

theorem card_residue_le (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ) :
    Nat.card (Residue D T k) ≤ Nat.card (Residue D T 1) ^ k := by
  have := residue_finite D T hT
  calc Nat.card (Residue D T k) ≤ Nat.card (Fin k → Residue D T 1) :=
        Nat.card_le_card_of_surjective _ (digits_surjective D T k)
    _ = Nat.card (Residue D T 1) ^ k := by rw [Nat.card_fun, Nat.card_fin]

end B0199.Moment.Means
