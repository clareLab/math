module

public import B0198.RamifiedCharacters.Descent.CrossedSignReduction
public import B0198.RamifiedCharacters.Algebra.AffineIsometries

public section

namespace B0198.RamifiedCharacters

variable {I M : Type} [DecidableEq I] [AddCommGroup M]

theorem coefficient_translation_congr (l : List I) {c d : Finset I → M} (t : Finset I)
    (h : ∀ u ⊆ t, c u = d u) : coefficientTranslation l c t = coefficientTranslation l d t := by
  induction l generalizing t with
  | nil => exact h t Finset.Subset.rfl
  | cons i l ih =>
    rw [coefficientTranslation, coefficientTranslation, ih t h,
      ih (t.erase i) (fun u hu => h u (hu.trans (Finset.erase_subset _ _)))]

theorem coefficient_translation_insert (l : List I) (c : Finset I → M) (i : I)
    (hi : i ∉ l) (t : Finset I) :
    coefficientTranslation l c (insert i t) =
      coefficientTranslation l (fun u => c (insert i u)) t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    have hai : a ≠ i := fun e => hi (List.mem_cons.mpr (.inl e.symm))
    have h : i ∉ l := fun e => hi (List.mem_cons.mpr (.inr e))
    simp only [coefficientTranslation, Finset.mem_insert, hai, false_or,
      Finset.erase_insert_of_ne hai.symm, ih h]

theorem binary_translation : Statements.BinaryTranslation := by
  intro I M _ _ _ l c t
  constructor
  · intro lower
    induction l generalizing t with
    | nil => rfl
    | cons i l ih =>
      rw [coefficientTranslation, ih t lower]
      split
      · next hi =>
        have hs := Finset.erase_ssubset hi
        rw [ih _ (fun u hu => lower u (hu.trans hs)), lower _ hs, zero_sub]
        exact neg_eq_of_add_eq_zero_right (binary_sum _)
      · rfl
  intro i hi ht b
  have two : ∀ r : Binary, r = 0 ∨ r = 1 := by decide
  rcases two b with rfl | rfl
  · simp [signList, coefficient_translation_insert l c i hi]
  simp only [signList, one_ne_zero, ite_false, coefficientTranslation,
    Finset.mem_insert_self, ite_true, Finset.erase_insert ht,
    coefficient_translation_insert l c i hi, one_smul, sub_eq_add_neg]
  rw [neg_eq_of_add_eq_zero_right (binary_sum _), add_comm]

end B0198.RamifiedCharacters
