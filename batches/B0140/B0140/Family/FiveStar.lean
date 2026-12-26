module

public import B0140.Family.StarSpan

@[expose] public section

namespace B0140

open B0047

def fiveStarWeight : Fin 5 → ℕ := ![2, 1, 1, 1, 1]

def fourSetSign (j : Fin 5) : ℤ := if j = 0 then 1 else -1

def pairCoefficient (a b : Fin 5) : ℤ := if a < b then (if a = 0 then 3 else 1) else 0

theorem fiveStarWeight_identity_int : ∀ X : Finset (Fin 5),
    4 * (starCutNat fiveStarWeight X : ℤ) =
      ∑ j, fourSetSign j * (((X ∩ Finset.univ.erase j).card % 2 : ℕ) : ℤ) +
        ∑ a, ∑ b, pairCoefficient a b * (((X ∩ {a, b}).card % 2 : ℕ) : ℤ) := by
  decide +kernel

theorem fiveStarWeight_identity :
    (4 : ℝ) • starCut fiveStarWeight =
      ∑ j, (fourSetSign j : ℝ) • parityTable (Finset.univ.erase j) +
        ∑ a, ∑ b, (pairCoefficient a b : ℝ) • parityTable ({a, b} : Finset (Fin 5)) := by
  funext X
  have h := fiveStarWeight_identity_int X
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
    starCut_eq_intCast, parityTable_eq_natCast]
  exact_mod_cast h

variable {L : Type} [Fintype L] [DecidableEq L]

theorem parityTable_mem_of_fiveStarWeight {S : Submodule ℝ (Finset L → ℝ)} {ι : Fin 5 → L}
    (hι : Function.Injective ι) (j : Fin 5) (hstar : starCut (mapWeight ι fiveStarWeight) ∈ S)
    (hpair : ∀ a b : Fin 5, a < b → parityTable {ι a, ι b} ∈ S)
    (hother : ∀ j' : Fin 5, j' ≠ j →
      parityTable ((Finset.univ.erase j').map ⟨ι, hι⟩) ∈ S) :
    parityTable ((Finset.univ.erase j).map ⟨ι, hι⟩) ∈ S := by
  have hid := congrArg (pullbackMap ι) fiveStarWeight_identity
  simp only [map_add, map_sum, map_smul] at hid
  have hp : ∀ E : Finset (Fin 5),
      pullbackMap ι (parityTable E) = parityTable (E.map ⟨ι, hι⟩) := fun E =>
    pullbackTable_parityTable hι E
  have hs : pullbackMap ι (starCut fiveStarWeight) = starCut (mapWeight ι fiveStarWeight) :=
    (starCut_mapWeight hι fiveStarWeight).symm
  simp only [hp, hs] at hid
  have hpairs : ∑ a, ∑ b, (pairCoefficient a b : ℝ) •
      parityTable (({a, b} : Finset (Fin 5)).map ⟨ι, hι⟩) ∈ S := by
    refine S.sum_mem fun a _ => S.sum_mem fun b _ => ?_
    by_cases hab : a < b
    · refine S.smul_mem _ ?_
      rw [Finset.map_insert, Finset.map_singleton]
      exact hpair a b hab
    · rw [pairCoefficient, ite_eq_right hab, Int.cast_zero, zero_smul]
      exact S.zero_mem
  have hrest : ∑ j' ∈ Finset.univ.erase j, (fourSetSign j' : ℝ) •
      parityTable ((Finset.univ.erase j').map ⟨ι, hι⟩) ∈ S :=
    S.sum_mem fun j' hj' => S.smul_mem _ (hother j' (Finset.ne_of_mem_erase hj'))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hid
  have hsign : (fourSetSign j : ℝ) * fourSetSign j = 1 := by
    unfold fourSetSign
    split_ifs <;> norm_num
  set R := ∑ j' ∈ Finset.univ.erase j, (fourSetSign j' : ℝ) •
    parityTable ((Finset.univ.erase j').map ⟨ι, hι⟩)
  set P := ∑ a, ∑ b, (pairCoefficient a b : ℝ) •
    parityTable (({a, b} : Finset (Fin 5)).map ⟨ι, hι⟩)
  set χ := parityTable ((Finset.univ.erase j).map ⟨ι, hι⟩)
  have e : χ = (fourSetSign j : ℝ) • ((4 : ℝ) • starCut (mapWeight ι fiveStarWeight) - R - P) := by
    rw [hid]
    have e2 : (fourSetSign j : ℝ) • χ + R + P - R - P = (fourSetSign j : ℝ) • χ := by abel
    rw [e2, smul_smul, hsign, one_smul]
  rw [e]
  exact S.smul_mem _ (S.sub_mem (S.sub_mem (S.smul_mem _ hstar) hrest) hpairs)

end B0140
