module

public import B0155.Representation.Seminormal

@[expose] public section

namespace B0155

open Matrix Finset Equiv

noncomputable section

variable {n : ℕ}

theorem fin_ne_of_val_ne {N : ℕ} {x y : Fin N} (h : x.val ≠ y.val) : x ≠ y :=
  fun e => h (congrArg Fin.val e)

theorem inverseGap_comm (a b c d : Fin (n + 1)) :
    inverseGap a b * inverseGap c d = inverseGap c d * inverseGap a b := by
  unfold inverseGap
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext U
  ring

section Disjoint

variable {i j : Fin n}

theorem swap_apply_of_disjoint (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    Equiv.swap i.castSucc i.succ j.castSucc = j.castSucc ∧
      Equiv.swap i.castSucc i.succ j.succ = j.succ := by
  constructor <;> refine swap_apply_of_ne_of_ne (fin_ne_of_val_ne ?_) (fin_ne_of_val_ne ?_) <;>
    simp <;> omega

theorem gapAt_swapTableau_of_disjoint (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    {U : StandardTableau (n + 1)} (h : IsAdmissible i U) :
    gapAt j.castSucc j.succ (swapTableau i U) = gapAt j.castSucc j.succ U := by
  unfold gapAt
  rw [content_swapTableau h, content_swapTableau h, (swap_apply_of_disjoint hij).1,
    (swap_apply_of_disjoint hij).2]

theorem isAdmissible_swapTableau_iff (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    {U : StandardTableau (n + 1)} (h : IsAdmissible i U) :
    IsAdmissible j (swapTableau i U) ↔ IsAdmissible j U := by
  rw [isAdmissible_iff, isAdmissible_iff, gapAt_swapTableau_of_disjoint hij h]

theorem swapTableau_comm (hij : i.val + 2 ≤ j.val) {U : StandardTableau (n + 1)}
    (hi : IsAdmissible i U) (hj : IsAdmissible j U) :
    swapTableau i (swapTableau j U) = swapTableau j (swapTableau i U) := by
  have hji : j.val + 2 ≤ i.val ∨ i.val + 2 ≤ j.val := Or.inr hij
  have hij' : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := Or.inl hij
  have hi' : IsAdmissible i (swapTableau j U) := (isAdmissible_swapTableau_iff hji hj).2 hi
  have hj' : IsAdmissible j (swapTableau i U) := (isAdmissible_swapTableau_iff hij' hi).2 hj
  apply tableau_ext_of_content
  intro m
  rw [content_swapTableau hi', content_swapTableau hj, content_swapTableau hj',
    content_swapTableau hi]
  have e := swap_mul_swap_comm_of_le i.castSucc i.succ j.castSucc j.succ (succ_val_eq i)
    (succ_val_eq j) (by simpa using hij)
  have := congrArg (fun σ : Perm (Fin (n + 1)) => σ m) e
  simp only [Perm.mul_apply] at this
  rw [this]

theorem offDiagonalPart_comm (hij : i.val + 2 ≤ j.val) :
    offDiagonalPart i * offDiagonalPart j = offDiagonalPart j * offDiagonalPart i := by
  have hji : j.val + 2 ≤ i.val ∨ i.val + 2 ≤ j.val := Or.inr hij
  have hij' : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := Or.inl hij
  unfold offDiagonalPart
  rw [partialPerm_mul_partialPerm, partialPerm_mul_partialPerm]
  refine partialPerm_congr _ _ _ _ _ _ (fun U => ?_) fun U hU => ?_
  · constructor
    · rintro ⟨h1, h2⟩
      have h3 := (isAdmissible_swapTableau_iff hji h1).1 h2
      exact ⟨h3, (isAdmissible_swapTableau_iff hij' h3).2 h1⟩
    · rintro ⟨h1, h2⟩
      have h3 := (isAdmissible_swapTableau_iff hij' h1).1 h2
      exact ⟨h3, (isAdmissible_swapTableau_iff hji h3).2 h1⟩
  · obtain ⟨h1, h2⟩ := hU
    have h3 := (isAdmissible_swapTableau_iff hji h1).1 h2
    refine ⟨swapTableau_comm hij h3 h1, ?_⟩
    rw [gapAt_swapTableau_of_disjoint hji h1, gapAt_swapTableau_of_disjoint hij' h3]
    ring

theorem seminormalMatrix_comm (hij : i.val + 2 ≤ j.val) :
    seminormalMatrix i * seminormalMatrix j = seminormalMatrix j * seminormalMatrix i := by
  have hji : j.val + 2 ≤ i.val ∨ i.val + 2 ≤ j.val := Or.inr hij
  have hij' : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := Or.inl hij
  refine add_mul_add_comm_of (offDiagonalPart_comm hij) ?_ ?_ (inverseGap_comm _ _ _ _)
  · exact offDiagonalPart_mul_diagonal i _ _ fun U hU => by
      rw [gapAt_swapTableau_of_disjoint hij' hU]
  · exact offDiagonalPart_mul_diagonal j _ _ fun U hU => by
      rw [gapAt_swapTableau_of_disjoint hji hU]

end Disjoint

section Braid

variable {i j : Fin n} (hij : j.val = i.val + 1)

include hij

theorem castSucc_eq_succ_of_adjacent : j.castSucc = i.succ := Fin.ext (by simp [hij])

theorem adjacent_points_ne :
    i.castSucc ≠ j.succ ∧ i.succ ≠ j.succ ∧ i.castSucc ≠ i.succ := by
  refine ⟨fin_ne_of_val_ne ?_, fin_ne_of_val_ne ?_, fin_ne_of_val_ne ?_⟩ <;> simp <;> omega

theorem content_swapTableau_left {U : StandardTableau (n + 1)} (h : IsAdmissible i U) :
    content (swapTableau i U).1 i.castSucc = content U.1 i.succ ∧
      content (swapTableau i U).1 i.succ = content U.1 i.castSucc ∧
      content (swapTableau i U).1 j.succ = content U.1 j.succ := by
  obtain ⟨h1, h2, _⟩ := adjacent_points_ne hij
  refine ⟨?_, ?_, ?_⟩ <;> rw [content_swapTableau h]
  · rw [swap_apply_left]
  · rw [swap_apply_right]
  · rw [swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]

theorem content_swapTableau_right {U : StandardTableau (n + 1)} (h : IsAdmissible j U) :
    content (swapTableau j U).1 i.castSucc = content U.1 i.castSucc ∧
      content (swapTableau j U).1 i.succ = content U.1 j.succ ∧
      content (swapTableau j U).1 j.succ = content U.1 i.succ := by
  obtain ⟨h1, h2, h3⟩ := adjacent_points_ne hij
  have hb := castSucc_eq_succ_of_adjacent hij
  refine ⟨?_, ?_, ?_⟩ <;> rw [content_swapTableau h, hb]
  · rw [swap_apply_of_ne_of_ne h3 h1]
  · rw [swap_apply_left]
  · rw [swap_apply_right]

def IsLarge (x : ℤ) : Prop := x ≤ -2 ∨ 2 ≤ x

omit hij in
theorem isAdmissible_left_iff (U : StandardTableau (n + 1)) :
    IsAdmissible i U ↔ IsLarge (content U.1 i.succ - content U.1 i.castSucc) :=
  isAdmissible_iff i U

theorem isAdmissible_right_iff (U : StandardTableau (n + 1)) :
    IsAdmissible j U ↔ IsLarge (content U.1 j.succ - content U.1 i.succ) := by
  rw [isAdmissible_iff, ← castSucc_eq_succ_of_adjacent hij]
  rfl

theorem offDiagonalPart_braid :
    offDiagonalPart i * offDiagonalPart j * offDiagonalPart i =
      offDiagonalPart j * offDiagonalPart i * offDiagonalPart j := by
  have hb := castSucc_eq_succ_of_adjacent hij
  unfold offDiagonalPart
  simp only [partialPerm_mul_partialPerm]
  have key : ∀ U : StandardTableau (n + 1),
      (IsAdmissible i U ∧ IsAdmissible j (swapTableau i U) ∧
        IsAdmissible i (swapTableau j (swapTableau i U))) ↔
      IsLarge (content U.1 i.succ - content U.1 i.castSucc) ∧
        IsLarge (content U.1 j.succ - content U.1 i.castSucc) ∧
        IsLarge (content U.1 j.succ - content U.1 i.succ) := by
    intro U
    constructor
    · rintro ⟨h1, h2, h3⟩
      have L := content_swapTableau_left hij h1
      have R := content_swapTableau_right hij h2
      rw [isAdmissible_right_iff hij, L.2.2, L.2.1] at h2
      rw [isAdmissible_left_iff, R.2.1, R.1, L.2.2, L.1] at h3
      exact ⟨(isAdmissible_left_iff U).1 h1, h2, h3⟩
    · rintro ⟨g1, g2, g3⟩
      have h1 := (isAdmissible_left_iff U).2 g1
      have L := content_swapTableau_left hij h1
      have h2 : IsAdmissible j (swapTableau i U) := by
        rw [isAdmissible_right_iff hij, L.2.2, L.2.1]
        exact g2
      have R := content_swapTableau_right hij h2
      refine ⟨h1, h2, ?_⟩
      rw [isAdmissible_left_iff, R.2.1, R.1, L.2.2, L.1]
      exact g3
  have key' : ∀ U : StandardTableau (n + 1),
      (IsAdmissible j U ∧ IsAdmissible i (swapTableau j U) ∧
        IsAdmissible j (swapTableau i (swapTableau j U))) ↔
      IsLarge (content U.1 i.succ - content U.1 i.castSucc) ∧
        IsLarge (content U.1 j.succ - content U.1 i.castSucc) ∧
        IsLarge (content U.1 j.succ - content U.1 i.succ) := by
    intro U
    constructor
    · rintro ⟨h1, h2, h3⟩
      have R := content_swapTableau_right hij h1
      have L := content_swapTableau_left hij h2
      rw [isAdmissible_left_iff, R.2.1, R.1] at h2
      rw [isAdmissible_right_iff hij, L.2.2, L.2.1, R.2.2, R.1] at h3
      exact ⟨h3, h2, (isAdmissible_right_iff hij U).1 h1⟩
    · rintro ⟨g1, g2, g3⟩
      have h1 := (isAdmissible_right_iff hij U).2 g3
      have R := content_swapTableau_right hij h1
      have h2 : IsAdmissible i (swapTableau j U) := by
        rw [isAdmissible_left_iff, R.2.1, R.1]
        exact g2
      have L := content_swapTableau_left hij h2
      refine ⟨h1, h2, ?_⟩
      rw [isAdmissible_right_iff hij, L.2.2, L.2.1, R.2.2, R.1]
      exact g1
  refine partialPerm_congr _ _ _ _ _ _ (fun U => (key U).trans (key' U).symm) fun U hU => ?_
  obtain ⟨h1, h2, h3⟩ := hU
  obtain ⟨k1, k2, k3⟩ := (key' U).2 ((key U).1 ⟨h1, h2, h3⟩)
  have L1 := content_swapTableau_left hij h1
  have R2 := content_swapTableau_right hij h2
  have R1 := content_swapTableau_right hij k1
  have L2 := content_swapTableau_left hij k2
  refine ⟨?_, ?_⟩
  · apply tableau_ext_of_content
    intro m
    simp only [Function.comp_apply]
    rw [content_swapTableau h3, content_swapTableau h2, content_swapTableau h1,
      content_swapTableau k3, content_swapTableau k2, content_swapTableau k1, hb]
    have e := swap_braid i.castSucc i.succ j.succ (succ_val_eq i)
      (by rw [← hb]; exact succ_val_eq j)
    have := congrArg (fun σ : Perm (Fin (n + 1)) => σ m) e
    simp only [Perm.mul_apply] at this
    rw [this]
  · unfold gapAt
    rw [hb, L2.2.2, L2.2.1, R1.2.2, R1.2.1, R1.1, R2.2.1, R2.1, L1.2.2, L1.2.1, L1.1]
    ring

theorem seminormalMatrix_braid :
    seminormalMatrix i * seminormalMatrix j * seminormalMatrix i =
      seminormalMatrix j * seminormalMatrix i * seminormalMatrix j := by
  have hb := castSucc_eq_succ_of_adjacent hij
  obtain ⟨hne1, hne2, hne3⟩ := adjacent_points_ne hij
  unfold seminormalMatrix
  refine braid_of (H := inverseGap i.castSucc j.succ) (offDiagonalPart_mul_inverseGap i)
    ?_ ?_ (offDiagonalPart_mul_inverseGap j) ?_ ?_ (offDiagonalPart_mul_self i)
    (offDiagonalPart_mul_self j) (offDiagonalPart_braid hij) (inverseGap_comm _ _ _ _)
    (inverseGap_comm _ _ _ _) (inverseGap_comm _ _ _ _) ?_
  · refine offDiagonalPart_mul_diagonal i _ _ fun U hU => ?_
    unfold gapAt
    rw [(content_swapTableau_left hij hU).2.2, (content_swapTableau_left hij hU).1, hb]
  · refine offDiagonalPart_mul_diagonal i _ _ fun U hU => ?_
    unfold gapAt
    rw [hb, (content_swapTableau_left hij hU).2.2, (content_swapTableau_left hij hU).2.1]
  · refine offDiagonalPart_mul_diagonal j _ _ fun U hU => ?_
    unfold gapAt
    rw [(content_swapTableau_right hij hU).2.2, (content_swapTableau_right hij hU).1]
  · refine offDiagonalPart_mul_diagonal j _ _ fun U hU => ?_
    unfold gapAt
    rw [(content_swapTableau_right hij hU).2.1, (content_swapTableau_right hij hU).1]
  · unfold inverseGap
    simp only [diagonal_mul_diagonal]
    rw [diagonal_add]
    congr 1
    funext U
    have hx := gapAt_ne_zero i U
    have hy := gapAt_ne_zero j U
    have hz : content U.1 i.castSucc ≠ content U.1 j.succ :=
      content_ne_of_adjacent (isYamanouchi_tableau U) (succ_val_eq i)
        (by rw [← hb]; exact succ_val_eq j)
    unfold gapAt at hx hy ⊢
    rw [hb] at hy ⊢
    have hx' : ((content U.1 i.succ : ℝ) - content U.1 i.castSucc) ≠ 0 := by
      have : content U.1 i.succ - content U.1 i.castSucc ≠ 0 := hx
      exact_mod_cast this
    have hy' : ((content U.1 j.succ : ℝ) - content U.1 i.succ) ≠ 0 := by
      have : content U.1 j.succ - content U.1 i.succ ≠ 0 := hy
      exact_mod_cast this
    have hz' : ((content U.1 j.succ : ℝ) - content U.1 i.castSucc) ≠ 0 := by
      have : content U.1 j.succ - content U.1 i.castSucc ≠ 0 := fun h => hz (by omega)
      exact_mod_cast this
    push_cast
    field_simp
    ring

end Braid

end

end B0155
