module

public import B0140.Family.Basic

@[expose] public section

namespace B0140

open B0047

def tripartite {L : Type} [DecidableEq L] (t : Finset L → ℝ) (X Y Z W : Finset L) : ℝ :=
  t (X ∪ Y ∪ W) + t (X ∪ Z ∪ W) + t (Y ∪ Z ∪ W) + t W - t (X ∪ W) - t (Y ∪ W) - t (Z ∪ W) -
    t (X ∪ Y ∪ Z ∪ W)

def familyZ' (k t : ℕ) : Finset (Label k) :=
  Finset.univ.filter fun p => p.val = 4 ∨ (7 + 2 * t ≤ p.val ∧ p.val % 2 = 1)

def tripartiteForm (k : ℕ) (t : Finset (Label k) → ℝ) : ℝ :=
  2 * tripartite t (labelSet k {1}) (familyB k) (labelSet k {5}) (labelSet k {4}) +
    tripartite t (labelSet k {1}) (familyB k) (labelSet k {4}) (labelSet k {6}) +
    tripartite t (labelSet k {1, 5}) (labelSet k {6} ∪ familyA k) (labelSet k {4}) ∅ +
    tripartite t (labelSet k {1, 6}) (labelSet k {5} ∪ familyA k) (labelSet k {4}) ∅ +
    tripartite t (familyA k) (labelSet k {5}) (labelSet k {6}) ∅ +
    tripartite t (labelSet k {3}) (familyZ' k 0) (labelSet k {6}) (labelSet k {5}) +
    ∑ s ∈ Finset.range (k / 2), tripartite t (familyZ' k (s + 1)) (labelSet k {6})
      (labelSet k {8 + 2 * s}) (labelSet k {5} ∪ familyP k s)

section Sets

variable (k : ℕ)

macro "label_ext" : tactic => `(tactic| (
  ext p
  have hp := p.isLt
  simp only [Finset.mem_union, labelSet, familyA, familyB, familyZ, familyP, familyZ',
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, or_false, false_or]
    <;> constructor <;> intro h <;> omega))

theorem tripartite_first (t : Finset (Label k) → ℝ) :
    tripartite t (labelSet k {1}) (familyB k) (labelSet k {5}) (labelSet k {4}) =
      t (labelSet k {1, 4} ∪ familyB k) + t (labelSet k {1, 4, 5}) +
        t (labelSet k {4, 5} ∪ familyB k) + t (labelSet k {4}) - t (labelSet k {1, 4}) -
        t (labelSet k {4} ∪ familyB k) - t (labelSet k {4, 5}) -
        t (labelSet k {1, 4, 5} ∪ familyB k) := by
  have e1 : labelSet k {1} ∪ familyB k ∪ labelSet k {4} = labelSet k {1, 4} ∪ familyB k := by
    label_ext
  have e2 : labelSet k {1} ∪ labelSet k {5} ∪ labelSet k {4} = labelSet k {1, 4, 5} := by
    label_ext
  have e3 : familyB k ∪ labelSet k {5} ∪ labelSet k {4} = labelSet k {4, 5} ∪ familyB k := by
    label_ext
  have e4 : labelSet k {1} ∪ labelSet k {4} = labelSet k {1, 4} := by label_ext
  have e5 : familyB k ∪ labelSet k {4} = labelSet k {4} ∪ familyB k := by label_ext
  have e6 : labelSet k {5} ∪ labelSet k {4} = labelSet k {4, 5} := by label_ext
  have e7 : labelSet k {1} ∪ familyB k ∪ labelSet k {5} ∪ labelSet k {4} =
      labelSet k {1, 4, 5} ∪ familyB k := by label_ext
  rw [tripartite, e7, e1, e2, e3, e4, e5, e6]

theorem tripartite_second (t : Finset (Label k) → ℝ) :
    tripartite t (labelSet k {1}) (familyB k) (labelSet k {4}) (labelSet k {6}) =
      t (labelSet k {1, 6} ∪ familyB k) + t (labelSet k {1, 4, 6}) +
        t (labelSet k {4, 6} ∪ familyB k) + t (labelSet k {6}) - t (labelSet k {1, 6}) -
        t (labelSet k {6} ∪ familyB k) - t (labelSet k {4, 6}) -
        t (labelSet k {1, 4, 6} ∪ familyB k) := by
  have e1 : labelSet k {1} ∪ familyB k ∪ labelSet k {6} = labelSet k {1, 6} ∪ familyB k := by
    label_ext
  have e2 : labelSet k {1} ∪ labelSet k {4} ∪ labelSet k {6} = labelSet k {1, 4, 6} := by
    label_ext
  have e3 : familyB k ∪ labelSet k {4} ∪ labelSet k {6} = labelSet k {4, 6} ∪ familyB k := by
    label_ext
  have e4 : labelSet k {1} ∪ labelSet k {6} = labelSet k {1, 6} := by label_ext
  have e5 : familyB k ∪ labelSet k {6} = labelSet k {6} ∪ familyB k := by label_ext
  have e6 : labelSet k {4} ∪ labelSet k {6} = labelSet k {4, 6} := by label_ext
  have e7 : labelSet k {1} ∪ familyB k ∪ labelSet k {4} ∪ labelSet k {6} =
      labelSet k {1, 4, 6} ∪ familyB k := by label_ext
  rw [tripartite, e7, e1, e2, e3, e4, e5, e6]

theorem tripartite_third (t : Finset (Label k) → ℝ) :
    tripartite t (labelSet k {1, 5}) (labelSet k {6} ∪ familyA k) (labelSet k {4}) ∅ =
      t (labelSet k {1, 5, 6} ∪ familyA k) + t (labelSet k {1, 4, 5}) +
        t (labelSet k {4, 6} ∪ familyA k) + t ∅ - t (labelSet k {1, 5}) -
        t (labelSet k {6} ∪ familyA k) - t (labelSet k {4}) -
        t (labelSet k {1, 4, 5, 6} ∪ familyA k) := by
  have e1 : labelSet k {1, 5} ∪ (labelSet k {6} ∪ familyA k) ∪ ∅ =
      labelSet k {1, 5, 6} ∪ familyA k := by label_ext
  have e2 : labelSet k {1, 5} ∪ labelSet k {4} ∪ ∅ = labelSet k {1, 4, 5} := by label_ext
  have e3 : labelSet k {6} ∪ familyA k ∪ labelSet k {4} ∪ ∅ =
      labelSet k {4, 6} ∪ familyA k := by label_ext
  have e7 : labelSet k {1, 5} ∪ (labelSet k {6} ∪ familyA k) ∪ labelSet k {4} ∪ ∅ =
      labelSet k {1, 4, 5, 6} ∪ familyA k := by label_ext
  rw [tripartite, e7, e1, e2, e3, Finset.union_empty, Finset.union_empty, Finset.union_empty]

theorem tripartite_fourth (t : Finset (Label k) → ℝ) :
    tripartite t (labelSet k {1, 6}) (labelSet k {5} ∪ familyA k) (labelSet k {4}) ∅ =
      t (labelSet k {1, 5, 6} ∪ familyA k) + t (labelSet k {1, 4, 6}) +
        t (labelSet k {4, 5} ∪ familyA k) + t ∅ - t (labelSet k {1, 6}) -
        t (labelSet k {5} ∪ familyA k) - t (labelSet k {4}) -
        t (labelSet k {1, 4, 5, 6} ∪ familyA k) := by
  have e1 : labelSet k {1, 6} ∪ (labelSet k {5} ∪ familyA k) ∪ ∅ =
      labelSet k {1, 5, 6} ∪ familyA k := by label_ext
  have e2 : labelSet k {1, 6} ∪ labelSet k {4} ∪ ∅ = labelSet k {1, 4, 6} := by label_ext
  have e3 : labelSet k {5} ∪ familyA k ∪ labelSet k {4} ∪ ∅ =
      labelSet k {4, 5} ∪ familyA k := by label_ext
  have e7 : labelSet k {1, 6} ∪ (labelSet k {5} ∪ familyA k) ∪ labelSet k {4} ∪ ∅ =
      labelSet k {1, 4, 5, 6} ∪ familyA k := by label_ext
  rw [tripartite, e7, e1, e2, e3, Finset.union_empty, Finset.union_empty, Finset.union_empty]

theorem tripartite_fifth (t : Finset (Label k) → ℝ) :
    tripartite t (familyA k) (labelSet k {5}) (labelSet k {6}) ∅ =
      t (labelSet k {5} ∪ familyA k) + t (labelSet k {6} ∪ familyA k) + t (labelSet k {5, 6}) +
        t ∅ - t (familyA k) - t (labelSet k {5}) - t (labelSet k {6}) -
        t (labelSet k {5, 6} ∪ familyA k) := by
  have e1 : familyA k ∪ labelSet k {5} ∪ ∅ = labelSet k {5} ∪ familyA k := by label_ext
  have e2 : familyA k ∪ labelSet k {6} ∪ ∅ = labelSet k {6} ∪ familyA k := by label_ext
  have e3 : labelSet k {5} ∪ labelSet k {6} ∪ ∅ = labelSet k {5, 6} := by label_ext
  have e7 : familyA k ∪ labelSet k {5} ∪ labelSet k {6} ∪ ∅ =
      labelSet k {5, 6} ∪ familyA k := by label_ext
  rw [tripartite, e7, e1, e2, e3, Finset.union_empty, Finset.union_empty, Finset.union_empty]

theorem tripartite_sixth (t : Finset (Label k) → ℝ) :
    tripartite t (labelSet k {3}) (familyZ' k 0) (labelSet k {6}) (labelSet k {5}) =
      t (familyZ k 0 ∪ familyP k 0) + t (labelSet k {5, 6} ∪ familyP k 0) +
        t (familyZ k 0 ∪ labelSet k {6}) + t (labelSet k {5}) -
        t (labelSet k {5} ∪ familyP k 0) - t (familyZ k 0) - t (labelSet k {5, 6}) -
        t (familyZ k 0 ∪ familyP k 0 ∪ labelSet k {6}) := by
  have e1 : labelSet k {3} ∪ familyZ' k 0 ∪ labelSet k {5} = familyZ k 0 ∪ familyP k 0 := by
    label_ext
  have e2 : labelSet k {3} ∪ labelSet k {6} ∪ labelSet k {5} =
      labelSet k {5, 6} ∪ familyP k 0 := by label_ext
  have e3 : familyZ' k 0 ∪ labelSet k {6} ∪ labelSet k {5} = familyZ k 0 ∪ labelSet k {6} := by
    label_ext
  have e4 : labelSet k {3} ∪ labelSet k {5} = labelSet k {5} ∪ familyP k 0 := by label_ext
  have e5 : familyZ' k 0 ∪ labelSet k {5} = familyZ k 0 := by label_ext
  have e6 : labelSet k {6} ∪ labelSet k {5} = labelSet k {5, 6} := by label_ext
  have e7 : labelSet k {3} ∪ familyZ' k 0 ∪ labelSet k {6} ∪ labelSet k {5} =
      familyZ k 0 ∪ familyP k 0 ∪ labelSet k {6} := by label_ext
  rw [tripartite, e7, e1, e2, e3, e4, e5, e6]

theorem tripartite_tail (s : ℕ) (t : Finset (Label k) → ℝ) :
    tripartite t (familyZ' k (s + 1)) (labelSet k {6}) (labelSet k {8 + 2 * s})
        (labelSet k {5} ∪ familyP k s) =
      t (familyZ k (s + 1) ∪ familyP k s ∪ labelSet k {6}) +
        t (familyZ k (s + 1) ∪ familyP k (s + 1)) + t (labelSet k {5, 6} ∪ familyP k (s + 1)) +
        t (labelSet k {5} ∪ familyP k s) - t (familyZ k (s + 1) ∪ familyP k s) -
        t (labelSet k {5, 6} ∪ familyP k s) - t (labelSet k {5} ∪ familyP k (s + 1)) -
        t (familyZ k (s + 1) ∪ familyP k (s + 1) ∪ labelSet k {6}) := by
  have e1 : familyZ' k (s + 1) ∪ labelSet k {6} ∪ (labelSet k {5} ∪ familyP k s) =
      familyZ k (s + 1) ∪ familyP k s ∪ labelSet k {6} := by label_ext
  have e2 : familyZ' k (s + 1) ∪ labelSet k {8 + 2 * s} ∪ (labelSet k {5} ∪ familyP k s) =
      familyZ k (s + 1) ∪ familyP k (s + 1) := by label_ext
  have e3 : labelSet k {6} ∪ labelSet k {8 + 2 * s} ∪ (labelSet k {5} ∪ familyP k s) =
      labelSet k {5, 6} ∪ familyP k (s + 1) := by label_ext
  have e4 : familyZ' k (s + 1) ∪ (labelSet k {5} ∪ familyP k s) =
      familyZ k (s + 1) ∪ familyP k s := by label_ext
  have e5 : labelSet k {6} ∪ (labelSet k {5} ∪ familyP k s) =
      labelSet k {5, 6} ∪ familyP k s := by label_ext
  have e6 : labelSet k {8 + 2 * s} ∪ (labelSet k {5} ∪ familyP k s) =
      labelSet k {5} ∪ familyP k (s + 1) := by label_ext
  have e7 : familyZ' k (s + 1) ∪ labelSet k {6} ∪ labelSet k {8 + 2 * s} ∪
      (labelSet k {5} ∪ familyP k s) =
      familyZ k (s + 1) ∪ familyP k (s + 1) ∪ labelSet k {6} := by label_ext
  rw [tripartite, e7, e1, e2, e3, e4, e5, e6]

theorem familyP_half : familyP k (k / 2) = familyB k := by label_ext

theorem familyZ_half_union_familyP (h : k % 2 = 0) :
    familyZ k (k / 2) ∪ familyP k (k / 2) = labelSet k {4, 5} ∪ familyB k := by label_ext

theorem familyZ_half_union_familyP_union (h : k % 2 = 0) :
    familyZ k (k / 2) ∪ familyP k (k / 2) ∪ labelSet k {6} = labelSet k {4, 5, 6} ∪ familyB k := by
  label_ext

end Sets

theorem evalTerms_append {L : Type} (t : Finset L → ℝ) (l l' : List (ℕ × Finset L)) :
    evalTerms t (l ++ l') = evalTerms t l + evalTerms t l' := by
  simp [evalTerms]

theorem evalTerms_map_range {L : Type} (t : Finset L → ℝ) (r : ℕ) (X : ℕ → Finset L) :
    evalTerms t ((List.range r).map fun s => (1, X s)) = ∑ s ∈ Finset.range r, t (X s) := by
  induction r with
  | zero => simp [evalTerms]
  | succ r ih =>
    rw [List.range_succ, List.map_append, evalTerms_append, ih, Finset.sum_range_succ]
    simp [evalTerms]

theorem familyF_eq_tripartiteForm (k : ℕ) (t : Finset (Label k) → ℝ) :
    familyF k t = tripartiteForm k t - 3 * t ∅ := by
  have hsum : ∀ f : ℕ → ℝ, ∑ s ∈ Finset.range (k / 2 + 1), f s =
      f 0 + ∑ s ∈ Finset.range (k / 2), f (s + 1) :=
    fun f => by rw [Finset.sum_range_succ', add_comm]
  have htel : ∀ f : ℕ → ℝ, ∑ s ∈ Finset.range (k / 2), f (s + 1) =
      ∑ s ∈ Finset.range (k / 2), f s + f (k / 2) - f 0 := fun f => by
    have h := Finset.sum_range_succ f (k / 2)
    rw [hsum f] at h
    linarith
  have hlad : ∑ s ∈ Finset.range (k / 2), tripartite t (familyZ' k (s + 1)) (labelSet k {6})
      (labelSet k {8 + 2 * s}) (labelSet k {5} ∪ familyP k s) =
      ∑ s ∈ Finset.range (k / 2), t (familyZ k (s + 1) ∪ familyP k s ∪ labelSet k {6}) +
        ∑ s ∈ Finset.range (k / 2), t (familyZ k (s + 1) ∪ familyP k (s + 1)) +
        ∑ s ∈ Finset.range (k / 2), t (labelSet k {5, 6} ∪ familyP k (s + 1)) +
        ∑ s ∈ Finset.range (k / 2), t (labelSet k {5} ∪ familyP k s) -
        ∑ s ∈ Finset.range (k / 2), t (familyZ k (s + 1) ∪ familyP k s) -
        ∑ s ∈ Finset.range (k / 2), t (labelSet k {5, 6} ∪ familyP k s) -
        ∑ s ∈ Finset.range (k / 2), t (labelSet k {5} ∪ familyP k (s + 1)) -
        ∑ s ∈ Finset.range (k / 2),
          t (familyZ k (s + 1) ∪ familyP k (s + 1) ∪ labelSet k {6}) := by
    rw [Finset.sum_congr rfl fun s _ => tripartite_tail k s t]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h56 : ∑ s ∈ Finset.range (k / 2), t (labelSet k {5, 6} ∪ familyP k (s + 1)) =
      ∑ s ∈ Finset.range (k / 2), t (labelSet k {5, 6} ∪ familyP k s) +
        t (labelSet k {5, 6} ∪ familyB k) - t (labelSet k {5, 6} ∪ familyP k 0) := by
    rw [← familyP_half k]
    exact htel fun s => t (labelSet k {5, 6} ∪ familyP k s)
  have h5 : ∑ s ∈ Finset.range (k / 2), t (labelSet k {5} ∪ familyP k (s + 1)) =
      ∑ s ∈ Finset.range (k / 2), t (labelSet k {5} ∪ familyP k s) +
        t (labelSet k {5} ∪ familyB k) - t (labelSet k {5} ∪ familyP k 0) := by
    rw [← familyP_half k]
    exact htel fun s => t (labelSet k {5} ∪ familyP k s)
  have hZP : ∑ s ∈ Finset.range (k / 2 + 1), t (familyZ k s ∪ familyP k s) =
      t (familyZ k 0 ∪ familyP k 0) +
        ∑ s ∈ Finset.range (k / 2), t (familyZ k (s + 1) ∪ familyP k (s + 1)) :=
    hsum fun s => t (familyZ k s ∪ familyP k s)
  have hZP6 : ∑ s ∈ Finset.range (k / 2 + 1), t (familyZ k s ∪ familyP k s ∪ labelSet k {6}) =
      t (familyZ k 0 ∪ familyP k 0 ∪ labelSet k {6}) +
        ∑ s ∈ Finset.range (k / 2),
          t (familyZ k (s + 1) ∪ familyP k (s + 1) ∪ labelSet k {6}) :=
    hsum fun s => t (familyZ k s ∪ familyP k s ∪ labelSet k {6})
  have hL : evalTerms t (familyLeft k) =
      2 * t (labelSet k {1, 4} ∪ familyB k) + t (labelSet k {1, 6} ∪ familyB k) +
        3 * t (labelSet k {1, 4, 5}) + 2 * t (labelSet k {1, 4, 6}) +
        t (labelSet k {4, 6} ∪ familyA k) + t (labelSet k {4, 6} ∪ familyB k) +
        t (labelSet k {5, 6} ∪ familyB k) + 2 * t (labelSet k {1, 5, 6} ∪ familyA k) +
        t (labelSet k {4, 5} ∪ familyA k) + t (familyZ k 0 ∪ labelSet k {6}) +
        ((if k % 2 = 1 then 2 else 3 : ℕ) : ℝ) * t (labelSet k {4, 5} ∪ familyB k) +
        ∑ s ∈ Finset.range ((k + 1) / 2), t (familyZ k s ∪ familyP k s) +
        ∑ s ∈ Finset.range (k / 2), t (familyZ k (s + 1) ∪ familyP k s ∪ labelSet k {6}) := by
    rw [familyLeft, evalTerms_append, evalTerms_append, evalTerms_map_range,
      evalTerms_map_range]
    simp only [evalTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    ring
  have hR : evalTerms t (familyRight k) =
      t (familyA k) + 2 * t (labelSet k {1, 4}) + t (labelSet k {1, 5}) +
        2 * t (labelSet k {1, 6}) + 2 * t (labelSet k {4} ∪ familyB k) +
        t (labelSet k {5} ∪ familyB k) + t (labelSet k {6} ∪ familyB k) +
        t (labelSet k {4, 6}) + t (labelSet k {5, 6} ∪ familyA k) +
        2 * t (labelSet k {1, 4, 5} ∪ familyB k) + t (labelSet k {1, 4, 6} ∪ familyB k) +
        2 * t (labelSet k {1, 4, 5, 6} ∪ familyA k) + 2 * t (labelSet k {4, 5}) +
        t (familyZ k 0) +
        ∑ s ∈ Finset.range (k / 2), t (familyZ k (s + 1) ∪ familyP k s) +
        ∑ s ∈ Finset.range ((k + 1) / 2), t (familyZ k s ∪ familyP k s ∪ labelSet k {6}) +
        ((if k % 2 = 0 then 1 else 0 : ℕ) : ℝ) * t (labelSet k {4, 5, 6} ∪ familyB k) := by
    rw [familyRight, evalTerms_append, evalTerms_append, evalTerms_append, evalTerms_map_range,
      evalTerms_map_range]
    simp only [evalTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    ring
  rw [familyF, hL, hR, tripartiteForm, hlad, tripartite_first, tripartite_second,
    tripartite_third, tripartite_fourth, tripartite_fifth, tripartite_sixth]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have ha : (k + 1) / 2 = k / 2 := by omega
    have hZPb : ∑ s ∈ Finset.range (k / 2 + 1), t (familyZ k s ∪ familyP k s) =
        ∑ s ∈ Finset.range (k / 2), t (familyZ k s ∪ familyP k s) +
          t (labelSet k {4, 5} ∪ familyB k) := by
      rw [Finset.sum_range_succ, familyZ_half_union_familyP k hk]
    have hZP6b : ∑ s ∈ Finset.range (k / 2 + 1),
        t (familyZ k s ∪ familyP k s ∪ labelSet k {6}) =
        ∑ s ∈ Finset.range (k / 2), t (familyZ k s ∪ familyP k s ∪ labelSet k {6}) +
          t (labelSet k {4, 5, 6} ∪ familyB k) := by
      rw [Finset.sum_range_succ, familyZ_half_union_familyP_union k hk]
    rw [ha, ite_eq_right (show ¬ k % 2 = 1 by omega), ite_eq_left hk]
    push_cast
    linarith
  · have ha : (k + 1) / 2 = k / 2 + 1 := by omega
    rw [ha, ite_eq_left hk, ite_eq_right (show ¬ k % 2 = 0 by omega)]
    push_cast
    linarith

end B0140
