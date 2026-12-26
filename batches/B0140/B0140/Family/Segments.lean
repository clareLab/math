module

public import B0140.Family.Evaluation
public import B0140.Parity.PivotStar

@[expose] public section

namespace B0140

open B0047

theorem terms_segments (k : ℕ) : ∀ e ∈ familyLeft k ++ familyRight k,
    (∀ x y : Label k, x ∈ familyA k → y ∈ familyA k → x < y → x ∈ e.2 → y ∈ e.2) ∧
      ∀ x y : Label k, x ∈ familyB k → y ∈ familyB k → x < y → y ∈ e.2 → x ∈ e.2 := by
  simp only [familyLeft, familyRight, List.forall_mem_append, List.forall_mem_cons,
    List.forall_mem_map, List.mem_range, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, imp_and, forall_and]
  and_intros
  all_goals
    intros
    simp only [Finset.mem_union, labelSet, familyA, familyB, familyZ, familyP, Fin.lt_def,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at *
    omega

theorem evalTerms_eq_zero {L : Type} {t : Finset L → ℝ} {l : List (ℕ × Finset L)}
    (h : ∀ e ∈ l, t e.2 = 0) : evalTerms t l = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  rw [h e he, mul_zero]

variable {L : Type} [Fintype L] [DecidableEq L]

theorem parityTable_pair_eq_starCut {i j : L} (hij : i ≠ j) :
    parityTable {i, j} = starCut (indicatorWeight {i, j}) := by
  rw [parityTable_pair hij]
  have e : ∀ a, pairWeight i j a = (indicatorWeight {i, j} a : ℝ) := by
    intro a
    unfold pairWeight indicatorWeight
    by_cases hi : a = i <;> by_cases hj : a = j <;> simp_all
  funext X
  simp only [starCut, e]

def allSeparated (M : Finset L) (h : L) (X : Finset L) : ℝ :=
  if separatedCount M h X = M.card - 1 then 1 else 0

theorem starCut_pivotStarWeight_eq {M : Finset L} {h : L} (hh : h ∈ M) (hm : 4 ≤ M.card) :
    starCut (pivotStarWeight M h) =
      ∑ q ∈ M.erase h, parityTable {h, q} - (2 : ℝ) • allSeparated M h := by
  funext X
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, allSeparated]
  rw [starCut_pivotStarWeight hh hm, sum_parityTable_pair]

omit [Fintype L] in
theorem allSeparated_eq_zero {M : Finset L} {h : L} (hh : h ∈ M) {X : Finset L} {q : L}
    (hq : q ∈ M.erase h) (hqX : q ∈ X ↔ h ∈ X) : allSeparated M h X = 0 := by
  have hlt : separatedCount M h X < (M.erase h).card := by
    refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨q, hq, fun h' => ?_⟩)
    by_cases hX : h ∈ X <;> simp_all
  rw [Finset.card_erase_of_mem hh] at hlt
  rw [allSeparated, ite_eq_right (by omega)]

theorem familyF_pivotStarWeight_of_witness {k : ℕ} {E : Finset (Label k)} {h : Label k} (hh : h ∈ E)
    (hm : 4 ≤ E.card)
    (hw : ∀ e ∈ familyLeft k ++ familyRight k, ∃ q ∈ E.erase h, (q ∈ e.2 ↔ h ∈ e.2)) :
    familyF k (starCut (pivotStarWeight E h)) = 0 := by
  have hF := isLinearMap_familyF k
  have hsep : familyF k (allSeparated E h) = 0 := by
    rw [familyF, evalTerms_eq_zero, evalTerms_eq_zero, sub_zero]
    · intro e he
      obtain ⟨q, hq, hqe⟩ := hw e (List.mem_append_right _ he)
      exact allSeparated_eq_zero hh hq hqe
    · intro e he
      obtain ⟨q, hq, hqe⟩ := hw e (List.mem_append_left _ he)
      exact allSeparated_eq_zero hh hq hqe
  have hpair : ∀ q ∈ E.erase h, familyF k (parityTable {h, q}) = 0 := by
    intro q hq
    rw [parityTable_pair_eq_starCut (Finset.ne_of_mem_erase hq).symm]
    exact familyF_pair k (Finset.ne_of_mem_erase hq).symm
  rw [starCut_pivotStarWeight_eq hh hm, hF.map_sub, hF.map_smul, hsep, smul_zero, sub_zero]
  have hsum := map_sum (IsLinearMap.mk' _ hF) (fun q => parityTable {h, q}) (E.erase h)
  simp only [IsLinearMap.mk'_apply] at hsum
  rw [hsum]
  exact Finset.sum_eq_zero hpair

theorem familyF_pivotStarWeight_chainA {k : ℕ} {E : Finset (Label k)} {x h y : Label k}
    (hx : x ∈ E ∩ familyA k) (hh : h ∈ E ∩ familyA k) (hy : y ∈ E ∩ familyA k)
    (hxh : x < h) (hhy : h < y) (hm : 4 ≤ E.card) :
    familyF k (starCut (pivotStarWeight E h)) = 0 := by
  rw [Finset.mem_inter] at hx hh hy
  refine familyF_pivotStarWeight_of_witness hh.1 hm fun e he => ?_
  obtain ⟨hA, -⟩ := terms_segments k e he
  by_cases hhe : h ∈ e.2
  · exact ⟨y, Finset.mem_erase.mpr ⟨hhy.ne', hy.1⟩,
      ⟨fun _ => hhe, fun _ => hA h y hh.2 hy.2 hhy hhe⟩⟩
  · refine ⟨x, Finset.mem_erase.mpr ⟨hxh.ne, hx.1⟩, ⟨fun hxe => ?_, fun h' => absurd h' hhe⟩⟩
    exact absurd (hA x h hx.2 hh.2 hxh hxe) hhe

theorem familyF_pivotStarWeight_chainB {k : ℕ} {E : Finset (Label k)} {x h y : Label k}
    (hx : x ∈ E ∩ familyB k) (hh : h ∈ E ∩ familyB k) (hy : y ∈ E ∩ familyB k)
    (hxh : x < h) (hhy : h < y) (hm : 4 ≤ E.card) :
    familyF k (starCut (pivotStarWeight E h)) = 0 := by
  rw [Finset.mem_inter] at hx hh hy
  refine familyF_pivotStarWeight_of_witness hh.1 hm fun e he => ?_
  obtain ⟨-, hB⟩ := terms_segments k e he
  by_cases hhe : h ∈ e.2
  · exact ⟨x, Finset.mem_erase.mpr ⟨hxh.ne, hx.1⟩,
      ⟨fun _ => hhe, fun _ => hB x h hx.2 hh.2 hxh hhe⟩⟩
  · refine ⟨y, Finset.mem_erase.mpr ⟨hhy.ne', hy.1⟩, ⟨fun hye => ?_, fun h' => absurd h' hhe⟩⟩
    exact absurd (hB h y hh.2 hy.2 hhy hye) hhe

end B0140
