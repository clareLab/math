module

public import B0194.Rank.ToeplitzApproximation
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace B0194

open scoped Classical

variable {U : Type*} [Ring U] (p : SylvesterRank U)

def cyclicIndex (n : ℕ) : Fin (n + 1) ≃ Multiplicative (ZMod (n + 1)) :=
  (ZMod.finEquiv (n + 1)).toEquiv.trans Multiplicative.ofAdd

def cyclicExponent (n : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod (n + 1)) :=
  (Int.castRingHom (ZMod (n + 1))).toAddMonoidHom.toMultiplicative

theorem cyclicIndex_eq (n : ℕ) (i : Fin (n + 1)) :
    cyclicIndex n i = cyclicExponent n (Multiplicative.ofAdd (i.val : ℤ)) := by
  change Multiplicative.ofAdd (ZMod.finEquiv (n + 1) i) =
    Multiplicative.ofAdd (((i.val : ℤ) : ZMod (n + 1)))
  rw [Int.cast_natCast]
  exact congrArg Multiplicative.ofAdd
    (ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) i)).symm

theorem cyclicIndex_mul_iff (n : ℕ) (d : ℤ) (i j : Fin (n + 1))
    (hl : 0 ≤ d + j.val) (hu : d + j.val < (n : ℤ) + 1) :
    cyclicExponent n (Multiplicative.ofAdd d) * cyclicIndex n j = cyclicIndex n i ↔
      (i.val : ℤ) - j.val = d := by
  rw [cyclicIndex_eq n j, cyclicIndex_eq n i, ← map_mul, ← ofAdd_add]
  change ((d + j.val : ℤ) : ZMod (n + 1)) = ((i.val : ℤ) : ZMod (n + 1)) ↔ _
  constructor
  · intro he
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  · intro he
    rw [show d + j.val = (i.val : ℤ) by omega]

theorem rank_cyclicSection (d : ℤ) (z : U) (n : ℕ) (A : Mat U (n + 1) (n + 1))
    (h : ∀ i j, A i j =
      if cyclicExponent n (Multiplicative.ofAdd d) * cyclicIndex n j = cyclicIndex n i
      then z else 0) :
    p.rank (toeplitzSection (fun k => if k = d then z else 0) (n + 1) - A) ≤ d.natAbs := by
  let T := Finset.univ.filter fun j : Fin (n + 1) =>
    d + j.val < 0 ∨ (n : ℤ) + 1 ≤ d + j.val
  have ht : T.card ≤ d.natAbs := by
    rw [← Finset.card_range d.natAbs]
    by_cases hd : d < 0
    · apply Finset.card_le_card_of_injOn Fin.val
      · intro i hi
        have hh := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      · exact fun _ _ _ _ he => Fin.ext he
    · apply Finset.card_le_card_of_injOn (fun i : Fin (n + 1) => n - i.val)
      · intro i hi
        have hh := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by dsimp only; omega)
      · intro i _ j _ he
        dsimp only at he
        exact Fin.ext (by omega)
  refine (p.rank_le_card_add_card _ ∅ T ?_).trans ?_
  · intro i j _ hj
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have he := cyclicIndex_mul_iff n d i j (by omega) (by omega)
    simp only [Matrix.sub_apply, toeplitzSection, Matrix.of_apply, h, he, sub_self]
  · rw [Finset.card_empty, Nat.cast_zero, zero_add]
    exact Nat.cast_le.mpr ht

end B0194
