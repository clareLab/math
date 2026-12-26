module

public import B0140.Family.Reduction
public import B0140.Construction.Groupings

@[expose] public section

namespace B0140

open B0047

def evalTermsInt {L : Type} (t : Finset L → ℤ) (l : List (ℕ × Finset L)) : ℤ :=
  (l.map fun e => (e.1 : ℤ) * t e.2).sum

def familyFInt (k : ℕ) (t : Finset (Label k) → ℤ) : ℤ :=
  evalTermsInt t (familyLeft k) - evalTermsInt t (familyRight k)

theorem evalTerms_intCast {L : Type} (t : Finset L → ℤ) (l : List (ℕ × Finset L)) :
    evalTerms (fun X => (t X : ℝ)) l = (evalTermsInt t l : ℝ) := by
  induction l with
  | nil => simp [evalTerms, evalTermsInt]
  | cons e l ih =>
    simp only [evalTerms, evalTermsInt, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]

theorem familyF_intCast (k : ℕ) (t : Finset (Label k) → ℤ) :
    familyF k (fun X => (t X : ℝ)) = (familyFInt k t : ℝ) := by
  rw [familyF, familyFInt, evalTerms_intCast, evalTerms_intCast, Int.cast_sub]

def starCutNat {V : Type} [Fintype V] [DecidableEq V] (w : V → ℕ) (X : Finset V) : ℕ :=
  min (∑ x ∈ X, w x) (∑ x ∈ Xᶜ, w x)

theorem starCut_eq_intCast {V : Type} [Fintype V] [DecidableEq V] (w : V → ℕ) :
    starCut w = fun X => ((starCutNat w X : ℤ) : ℝ) := by
  funext X
  simp only [starCut, starCutNat, Nat.cast_min, Nat.cast_sum, Int.cast_min, Int.cast_sum,
    Int.cast_natCast]

theorem familyF_starCut (k : ℕ) (w : Label k → ℕ) :
    familyF k (starCut w) = (familyFInt k fun X => (starCutNat w X : ℤ)) := by
  rw [starCut_eq_intCast, familyF_intCast]

def indicatorWeight {V : Type} [DecidableEq V] (T : Finset V) (x : V) : ℕ :=
  if x ∈ T then 1 else 0

theorem tailCount_le_card {k : ℕ} (T : Finset (Label k)) : tailCount T ≤ T.card :=
  Finset.card_filter_le _ _

theorem labelSupport_indicatorWeight {k : ℕ} (T : Finset (Label k)) :
    labelSupport (indicatorWeight T) = T := by
  ext x
  simp [labelSupport, indicatorWeight]

theorem familyFInt_pair_small (k : ℕ) (hk : k ≤ 4) : ∀ i j : Label k, i < j →
    familyFInt k (fun X => (starCutNat (indicatorWeight {i, j}) X : ℤ)) = 0 := by
  interval_cases k <;> decide +kernel

theorem familyF_pair (k : ℕ) {i j : Label k} (hij : i ≠ j) :
    familyF k (starCut (indicatorWeight {i, j})) = 0 := by
  wlog hlt : i < j generalizing i j
  · rw [Finset.pair_comm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨k', hk', e, he, hw, heq⟩ := exists_familyF_starCut_eq k (indicatorWeight {i, j})
  have hcount := tailCount_le_card (labelSupport (indicatorWeight ({i, j} : Finset (Label k))))
  rw [labelSupport_indicatorWeight] at hcount hk'
  have h2 := Finset.card_le_two (a := i) (b := j)
  obtain ⟨i', rfl⟩ := hw i (by simp [indicatorWeight])
  obtain ⟨j', rfl⟩ := hw j (by simp [indicatorWeight])
  have hcomp : indicatorWeight {e i', e j'} ∘ e = indicatorWeight {i', j'} := by
    funext y
    simp only [Function.comp_apply, indicatorWeight, Finset.mem_insert, Finset.mem_singleton,
      he.1.injective.eq_iff]
  rw [heq, hcomp, familyF_starCut,
    familyFInt_pair_small k' (by omega) i' j' (he.1.lt_iff_lt.mp hlt), Int.cast_zero]

theorem familyFInt_starCut1234_zero :
    familyFInt 0 (fun X => (starCutNat (indicatorWeight (labelSet 0 {1, 2, 3, 4})) X : ℤ)) =
      6 := by
  decide +kernel

theorem familyF_starCut1234 (k : ℕ) :
    familyF k (starCut (indicatorWeight (labelSet k {1, 2, 3, 4}))) = 6 := by
  obtain ⟨k', hk', e, he, hw, heq⟩ :=
    exists_familyF_starCut_eq k (indicatorWeight (labelSet k {1, 2, 3, 4}))
  have h0 : tailCount (labelSupport (indicatorWeight (labelSet k {1, 2, 3, 4}))) = 0 := by
    rw [labelSupport_indicatorWeight, tailCount, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro x hx
    simp only [labelSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    omega
  obtain rfl : k' = 0 := by omega
  have hcomp : indicatorWeight (labelSet k {1, 2, 3, 4}) ∘ e =
      indicatorWeight (labelSet 0 {1, 2, 3, 4}) := by
    funext y
    have := he.2.1 y (by have := y.isLt; omega)
    simp only [Function.comp_apply, indicatorWeight, labelSet, Finset.mem_filter,
      Finset.mem_univ, true_and, this]
  rw [heq, hcomp, familyF_starCut, familyFInt_starCut1234_zero]
  norm_num

def witnessWeight (k : ℕ) (x : Label k) : ℕ :=
  if x.val = 1 ∨ x.val = 4 ∨ x.val = 5 then 3 else if x.val = 2 ∨ x.val = 3 ∨ x.val = 6 then 1
    else 0

theorem witnessWeight_eq_zero {k : ℕ} (x : Label k) (h : 7 ≤ x.val) : witnessWeight k x = 0 := by
  unfold witnessWeight
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem witnessWeight_comp {k' k : ℕ} {e : Label k' → Label k} (he : IsTailEmbedding e) :
    witnessWeight k ∘ e = witnessWeight k' := by
  funext y
  rcases lt_or_ge y.val 7 with h | h
  · simp only [Function.comp_apply, witnessWeight, he.2.1 y h]
  · rw [Function.comp_apply, witnessWeight_eq_zero _ (le_embedding_of_le he.1 he.2.1 h),
      witnessWeight_eq_zero _ h]

theorem familyFInt_witness_zero :
    familyFInt 0 (fun X => (starCutNat (witnessWeight 0) X : ℤ)) = 0 := by
  decide +kernel

theorem familyFInt_witness_add_small (k : ℕ) (hk : k ≤ 2) : ∀ i : Label k,
    1 ≤ familyFInt k (fun X => (starCutNat (addUnit (witnessWeight k) i) X : ℤ)) := by
  interval_cases k <;> decide +kernel

theorem familyF_witness (k : ℕ) : familyF k (starCut (witnessWeight k)) = 0 := by
  obtain ⟨k', hk', e, he, hw, heq⟩ := exists_familyF_starCut_eq k (witnessWeight k)
  have h0 : tailCount (labelSupport (witnessWeight k)) = 0 := by
    rw [tailCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx h7
    simp only [labelSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx (witnessWeight_eq_zero x h7)
  obtain rfl : k' = 0 := by omega
  rw [heq, witnessWeight_comp he, familyF_starCut, familyFInt_witness_zero, Int.cast_zero]

theorem familyF_witness_add (k : ℕ) (i : Label k) :
    1 ≤ familyF k (starCut (addUnit (witnessWeight k) i)) := by
  obtain ⟨k', hk', e, he, hw, heq⟩ := exists_familyF_starCut_eq k (addUnit (witnessWeight k) i)
  have hcount : tailCount (labelSupport (addUnit (witnessWeight k) i)) ≤ 1 := by
    refine (Finset.card_le_card (t := {i}) fun x hx => ?_).trans (Finset.card_singleton i).le
    rw [Finset.mem_filter] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [labelSupport, Finset.mem_filter] at hx1
    rw [Finset.mem_singleton]
    by_contra hxi
    apply hx1.2
    rw [addUnit, witnessWeight_eq_zero x hx2, ite_eq_right hxi]
  obtain ⟨i', rfl⟩ := hw i (by simp [addUnit])
  have hcomp : addUnit (witnessWeight k) (e i') ∘ e = addUnit (witnessWeight k') i' := by
    funext y
    have h := congrFun (witnessWeight_comp he) y
    simp only [Function.comp_apply] at h
    simp only [Function.comp_apply, addUnit, he.1.injective.eq_iff, h]
  rw [heq, hcomp, familyF_starCut]
  exact_mod_cast familyFInt_witness_add_small k' (by omega) i'

end B0140
