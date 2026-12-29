module

public import B0184.Cost.Stabilization

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {m : ℕ}

theorem flipAt_same (u : Bits m) (i : Fin m) : flipAt u i i = !(u i) := by
  simp [flipAt]

theorem flipAt_of_ne (u : Bits m) {i j : Fin m} (h : i ≠ j) : flipAt u i j = u j := by
  simp [flipAt, h]

theorem flipAt_flipAt (u : Bits m) (i : Fin m) : flipAt (flipAt u i) i = u := by
  funext j
  by_cases h : i = j
  · subst h
    simp [flipAt_same]
  · rw [flipAt_of_ne _ h, flipAt_of_ne _ h]

theorem flipAt_injective (i : Fin m) : Function.Injective (fun u : Bits m => flipAt u i) := by
  intro u u' h
  have := congrArg (fun w => flipAt w i) h
  simpa [flipAt_flipAt] using this

theorem eq_of_flipAt_eq {u : Bits m} {i j : Fin m} (h : flipAt u i = flipAt u j) : i = j := by
  by_contra hij
  have := congrFun h i
  rw [flipAt_same, flipAt_of_ne _ (Ne.symm hij)] at this
  cases hu : u i <;> simp [hu] at this

def trueCount (u : Bits m) (s : Finset (Fin m)) : ℕ := (s.filter fun i => u i = true).card

theorem trueCount_eq_erase (u : Bits m) {s : Finset (Fin m)} {i : Fin m} (hi : i ∈ s) :
    trueCount u s = trueCount u (s.erase i) + if u i = true then 1 else 0 := by
  unfold trueCount
  conv_lhs => rw [← insert_erase hi]
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rw [add_zero]

theorem trueCount_erase_flipAt (u : Bits m) (s : Finset (Fin m)) (i : Fin m) :
    trueCount (flipAt u i) (s.erase i) = trueCount u (s.erase i) := by
  unfold trueCount
  congr 1
  refine filter_congr fun j hj => ?_
  rw [flipAt_of_ne _ (Ne.symm (ne_of_mem_erase hj))]

theorem trueCount_flipAt_mod (u : Bits m) {s : Finset (Fin m)} {i : Fin m} (hi : i ∈ s) :
    trueCount (flipAt u i) s % 2 = (trueCount u s + 1) % 2 := by
  rw [trueCount_eq_erase _ hi, trueCount_eq_erase u hi, trueCount_erase_flipAt, flipAt_same]
  cases u i <;> simp; omega

def outside (u : Bits m) (s : Finset (Fin m)) : Bits m := fun i => if i ∈ s then false else u i

theorem outside_flipAt (u : Bits m) {s : Finset (Fin m)} {i : Fin m} (hi : i ∈ s) :
    outside (flipAt u i) s = outside u s := by
  funext j
  unfold outside
  by_cases hj : j ∈ s
  · simp [hj]
  · have : i ≠ j := fun h => hj (h ▸ hi)
    simp [hj, flipAt_of_ne _ this]

theorem parityData_eq (u : Bits m) (a : ℕ) (s : Finset (Fin m)) :
    parityData u a s = (a, outside u s, trueCount u s % 2) := rfl

theorem parityData_flipAt (u : Bits m) (a : ℕ) {s : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ s) : parityData (flipAt u i) a s = (a, outside u s, (trueCount u s + 1) % 2) := by
  rw [parityData_eq, outside_flipAt _ hi, trueCount_flipAt_mod _ hi]

theorem eq_of_parts {u u' : Bits m} {s t : Finset (Fin m)} {i : Fin m} (hst : s ∩ t = {i})
    (h1 : outside u s = outside u' s) (h2 : outside u t = outside u' t)
    (h3 : trueCount u s % 2 = trueCount u' s % 2) : u = u' := by
  have hoff : ∀ j, j ≠ i → u j = u' j := by
    intro j hj
    by_cases hs : j ∈ s
    · by_cases ht : j ∈ t
      · exact absurd (by simpa [hst] using mem_inter.2 ⟨hs, ht⟩) hj
      · have := congrFun h2 j
        simpa [outside, ht] using this
    · have := congrFun h1 j
      simpa [outside, hs] using this
  have his : i ∈ s := (mem_inter.1 (hst ▸ mem_singleton_self i)).1
  have he : trueCount u (s.erase i) = trueCount u' (s.erase i) := by
    unfold trueCount
    congr 1
    exact filter_congr fun j hj => by rw [hoff j (ne_of_mem_erase hj)]
  funext j
  by_cases hj : j = i
  · subst hj
    rw [trueCount_eq_erase u his, trueCount_eq_erase u' his, he] at h3
    cases hu : u j <;> cases hu' : u' j <;> simp [hu, hu'] at h3 ⊢ <;> omega
  · exact hoff j hj

theorem card_bits (m : ℕ) : Fintype.card (Bits m) = 2 ^ m := by
  simp

theorem card_bits_false {i : Fin m} :
    (univ.filter fun u : Bits m => u i = false).card * 2 = 2 ^ m := by
  have h1 : (univ.filter fun u : Bits m => u i = false).card =
      (univ.filter fun u : Bits m => u i = true).card := by
    refine card_bij (fun u _ => flipAt u i) (fun u hu => ?_) (fun u _ u' _ h =>
      flipAt_injective i h) (fun w hw => ⟨flipAt w i, ?_, flipAt_flipAt w i⟩)
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rw [flipAt_same, hu]
      rfl
    · simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rw [flipAt_same, hw]
      rfl
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Bits m)))
    (fun u => u i = false)
  rw [card_univ, card_bits] at h2
  have h3 : (univ.filter fun u : Bits m => ¬ u i = false) =
      univ.filter fun u : Bits m => u i = true := by
    ext u
    simp
  rw [h3, ← h1] at h2
  omega

end B0184
