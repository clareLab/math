module

public import B0198.RamifiedCharacters.Core.LiftCounts
import Mathlib.Analysis.Complex.ExponentialBounds

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

theorem oddSupport_finite (S : Finset (PrimeIdeal D.F)) (a : SquareClass D.F) :
    (oddSupport S a).Finite :=
  (finite_nonzero_order (Quotient.out a)).subset fun _ hp h =>
    hp.2 (by rw [h]; exact ⟨0, by norm_num⟩)

theorem largePrimes_subset (X : ℕ) (a : SquareClass D.F) :
    largePrimes D X a ⊆ oddSupport (enlargedSet D) a := fun _ hp => hp.1

theorem largePrimes_finite (X : ℕ) (a : SquareClass D.F) : (largePrimes D X a).Finite :=
  (oddSupport_finite _ a).subset (largePrimes_subset X a)

theorem oddSupport_eq_empty_of_lowGood_one {a : SquareClass D.F} (ha : a ∈ LowGood D 1) :
    oddSupport (enlargedSet D) a = ∅ := by
  have h : ((oddSupport (enlargedSet D) a).ncard : ℝ) ≤
      (regConst D).1 * Real.log (Real.log ((1 : ℕ) : ℝ)) := ha.1.1
  simp only [Nat.cast_one, Real.log_one, Real.log_zero, mul_zero, Nat.cast_nonpos] at h
  exact (Set.ncard_eq_zero (oddSupport_finite _ a)).1 h

theorem not_isFull_of_largePrimes_empty {d : LowDatum D} {k X : ℕ} {a : SquareClass D.F}
    {c : Gal(D.L/D.F) → Residue D d.lattice k} (h : largePrimes D X a = ∅) :
    ¬ IsFull d k X a c := by
  intro hfull
  have hset : {m : Residue D d.lattice 1 × ZMod 2 | ∃ p ∈ largePrimes D X a,
      ∃ g : Gal(D.L/D.F),
        m = (residueAction D d.lattice 1 g (inertiaLabel d k c p) + d.column g, 1)} = ∅ := by
    rw [h]
    ext m
    simp
  unfold IsFull at hfull
  rw [hset, AddSubgroup.closure_empty] at hfull
  have hmem : ((0, 1) : Residue D d.lattice 1 × ZMod 2) ∈ (⊥ : AddSubgroup _) := by
    rw [hfull]
    exact AddSubgroup.mem_top _
  rw [AddSubgroup.mem_bot] at hmem
  simp at hmem

theorem not_liftableGenerating_one (d : LowDatum D) (a : SquareClass D.F) :
    ¬ liftableGenerating d 1 a := by
  rintro ⟨ha, -, c, -, hfull, -⟩
  refine not_isFull_of_largePrimes_empty ?_ hfull
  exact Set.subset_empty_iff.1
    ((largePrimes_subset 1 a).trans (oddSupport_eq_empty_of_lowGood_one ha).subset)

theorem bOf_pos {X : ℕ} (hX : 3 ≤ X) : 0 < bOf X := by
  unfold bOf
  apply Real.log_pos
  have h3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he
    _ ≤ Real.log X := Real.log_le_log (by norm_num) h3

theorem nonempty_of_ncard_ge {α : Type} {s : Set α} {c : ℝ} (hc : 0 < c)
    (h : (s.ncard : ℝ) ≥ c) : s.Nonempty := by
  apply Set.nonempty_of_ncard_ne_zero
  intro h0
  rw [h0, Nat.cast_zero] at h
  linarith

theorem largePrimes_nonempty {X : ℕ} (hX : 3 ≤ X) {a : SquareClass D.F} (ha : a ∈ LowGood D X)
    (d : LowDatum D) [FiniteDimensional D.F (referenceField d)] :
    (largePrimes D X a).Nonempty := by
  have hK : referenceField d ∈ referenceFields D :=
    List.mem_map.2 ⟨d, Finset.mem_toList.2 (Finset.mem_univ d), rfl⟩
  have hI : (fun b : ℝ => (0.15 * b, 0.25 * b)) ∈ lowIntervals := List.mem_cons_self
  have hc : (0 : ℝ) < (0.25 * bOf X - 0.15 * bOf X) /
      (8 * (Module.finrank D.F (referenceField d) : ℝ)) := by
    have hb := bOf_pos hX
    have hf : 0 < Module.finrank D.F (referenceField d) := Module.finrank_pos
    apply div_pos
    · linarith
    · positivity
  obtain ⟨p, hp⟩ := nonempty_of_ncard_ge hc (ha.1.2.2.2.2.2 _ hK _ hI)
  exact ⟨p, hp.1⟩

end B0198.Moment
