module

public import B0192.Sylvester.Domain

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R] {ι κ : Type*}

theorem innerRank_rows_insert_le [Fintype κ] [DecidableEq ι] (A : Matrix ι κ R) (S : Finset ι)
    (i : ι) : innerRank (A.submatrix (Subtype.val : ↥(insert i S) → ι) id) ≤
      innerRank (A.submatrix (Subtype.val : S → ι) id) + 1 := by
  classical
  let g : ↥(insert i S) → S ⊕ Unit := fun x =>
    if h : x.1 ∈ S then Sum.inl ⟨x.1, h⟩ else Sum.inr ()
  have hg : A.submatrix (Subtype.val : ↥(insert i S) → ι) id =
      (fromRows (A.submatrix (Subtype.val : S → ι) id)
        (A.submatrix (fun _ : Unit => i) id)).submatrix
        g id := by
    ext x j
    by_cases h : x.1 ∈ S
    · simp [g, h]
    · have hx : x.1 = i := by
        rcases Finset.mem_insert.1 x.2 with hx | hx
        · exact hx
        · exact absurd hx h
      simp [g, hx, hx ▸ h]
  calc innerRank (A.submatrix (Subtype.val : ↥(insert i S) → ι) id)
      ≤ innerRank (fromRows (A.submatrix (Subtype.val : S → ι) id)
          (A.submatrix (fun _ : Unit => i) id)) := innerRank_le_of_eq_submatrix _ g id hg
    _ ≤ _ := (innerRank_fromRows_le _ _).trans (add_le_add le_rfl
          ((innerRank_le_height _).trans (by simp)))

theorem innerRank_cols_insert_le [Fintype ι] [DecidableEq κ] (A : Matrix ι κ R) (S : Finset κ)
    (i : κ) : innerRank (A.submatrix id (Subtype.val : ↥(insert i S) → κ)) ≤
      innerRank (A.submatrix id (Subtype.val : S → κ)) + 1 := by
  classical
  let g : ↥(insert i S) → S ⊕ Unit := fun x =>
    if h : x.1 ∈ S then Sum.inl ⟨x.1, h⟩ else Sum.inr ()
  have hg : A.submatrix id (Subtype.val : ↥(insert i S) → κ) =
      (fromCols (A.submatrix id (Subtype.val : S → κ))
        (A.submatrix id (fun _ : Unit => i))).submatrix
        id g := by
    ext j x
    by_cases h : x.1 ∈ S
    · simp [g, h]
    · have hx : x.1 = i := by
        rcases Finset.mem_insert.1 x.2 with hx | hx
        · exact hx
        · exact absurd hx h
      simp [g, hx, hx ▸ h]
  calc innerRank (A.submatrix id (Subtype.val : ↥(insert i S) → κ))
      ≤ innerRank (fromCols (A.submatrix id (Subtype.val : S → κ))
          (A.submatrix id (fun _ : Unit => i))) := innerRank_le_of_eq_submatrix _ id g hg
    _ ≤ _ := (innerRank_fromCols_le _ _).trans (add_le_add le_rfl
          ((innerRank_le_width _).trans (by simp)))

theorem innerRank_rows_mono [Fintype κ] (A : Matrix ι κ R) {S T : Finset ι} (h : S ⊆ T) :
    innerRank (A.submatrix (Subtype.val : S → ι) id) ≤
      innerRank (A.submatrix (Subtype.val : T → ι) id) :=
  innerRank_le_of_eq_submatrix _ (fun x => ⟨x.1, h x.2⟩) id rfl

theorem innerRank_cols_mono [Fintype κ] (A : Matrix ι κ R) {S T : Finset κ} (h : S ⊆ T) :
    innerRank (A.submatrix id (Subtype.val : S → κ)) ≤
      innerRank (A.submatrix id (Subtype.val : T → κ)) :=
  innerRank_le_of_eq_submatrix _ id (fun x => ⟨x.1, h x.2⟩) rfl

namespace IsSylvesterDomain

variable (hR : IsSylvesterDomain R)
include hR

theorem exists_rows [Fintype κ] [DecidableEq ι] (A : Matrix ι κ R) (S : Finset ι) :
    ∃ T ⊆ S, innerRank (A.submatrix (Subtype.val : T → ι) id) = T.card ∧
      innerRank (A.submatrix (Subtype.val : T → ι) id) =
        innerRank (A.submatrix (Subtype.val : S → ι) id) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_refl _, ?_, rfl⟩
    exact le_antisymm ((innerRank_le_height _).trans (by simp)) (by simp)
  | insert i S hi ih =>
    obtain ⟨T, hTS, hT, hTS'⟩ := ih
    have hiT : i ∉ T := fun h => hi (hTS h)
    have h1 := innerRank_rows_insert_le A S i
    have h2 := innerRank_rows_mono A (Finset.subset_insert i S)
    by_cases hc : T.card + 1 ≤ innerRank (A.submatrix (Subtype.val : ↥(insert i T) → ι) id)
    · refine ⟨insert i T, Finset.insert_subset_insert i hTS, ?_, ?_⟩
      · have h3 := innerRank_rows_insert_le A T i
        rw [Finset.card_insert_of_notMem hiT]
        omega
      · have h3 := innerRank_rows_insert_le A T i
        have h4 := innerRank_rows_mono A (Finset.insert_subset_insert i hTS)
        omega
    · refine ⟨T, hTS.trans (Finset.subset_insert i S), hT, ?_⟩
      have hY : innerRank (fromRows (A.submatrix (Subtype.val : T → ι) id)
          (A.submatrix (Subtype.val : S → ι) id)) =
          innerRank (A.submatrix (Subtype.val : T → ι) id) := by
        refine le_antisymm ?_ (innerRank_le_fromRows_left _ _)
        calc _ ≤ innerRank (A.submatrix (Subtype.val : S → ι) id) :=
              innerRank_le_of_eq_submatrix _ (Sum.elim (fun x => ⟨x.1, hTS x.2⟩) id) id
                (by ext (x | x) j <;> rfl)
          _ = _ := hTS'.symm
      have hZ : innerRank (fromRows (A.submatrix (Subtype.val : T → ι) id)
          (A.submatrix (fun _ : Unit => i) id)) =
          innerRank (A.submatrix (Subtype.val : T → ι) id) := by
        refine le_antisymm ?_ (innerRank_le_fromRows_left _ _)
        calc _ ≤ innerRank (A.submatrix (Subtype.val : ↥(insert i T) → ι) id) :=
              innerRank_le_of_eq_submatrix _
                (Sum.elim (fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
                  (fun _ => ⟨i, Finset.mem_insert_self i T⟩)) id
                (by ext (x | x) j <;> rfl)
          _ ≤ _ := by omega
      have hRS := hR.innerRank_fromRows_fromRows_le _ _ _ hY hZ
      have h5 : innerRank (A.submatrix (Subtype.val : ↥(insert i S) → ι) id) ≤
          innerRank (A.submatrix (Subtype.val : T → ι) id) := by
        refine le_trans (innerRank_le_of_eq_submatrix _
          (fun x => if h : x.1 ∈ S then Sum.inl (Sum.inr ⟨x.1, h⟩) else Sum.inr ()) id ?_) hRS
        ext x j
        by_cases h : x.1 ∈ S
        · simp [h]
        · have hx : x.1 = i := by
            rcases Finset.mem_insert.1 x.2 with hx | hx
            · exact hx
            · exact absurd hx h
          simp [hx, hx ▸ h]
      omega

theorem exists_cols [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ R) (S : Finset κ) :
    ∃ T ⊆ S, innerRank (A.submatrix id (Subtype.val : T → κ)) = T.card ∧
      innerRank (A.submatrix id (Subtype.val : T → κ)) =
        innerRank (A.submatrix id (Subtype.val : S → κ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_refl _, ?_, rfl⟩
    exact le_antisymm ((innerRank_le_width _).trans (by simp)) (by simp)
  | insert i S hi ih =>
    obtain ⟨T, hTS, hT, hTS'⟩ := ih
    have hiT : i ∉ T := fun h => hi (hTS h)
    have h1 := innerRank_cols_insert_le A S i
    have h2 := innerRank_cols_mono A (Finset.subset_insert i S)
    by_cases hc : T.card + 1 ≤ innerRank (A.submatrix id (Subtype.val : ↥(insert i T) → κ))
    · refine ⟨insert i T, Finset.insert_subset_insert i hTS, ?_, ?_⟩
      · have h3 := innerRank_cols_insert_le A T i
        rw [Finset.card_insert_of_notMem hiT]
        omega
      · have h3 := innerRank_cols_insert_le A T i
        have h4 := innerRank_cols_mono A (Finset.insert_subset_insert i hTS)
        omega
    · refine ⟨T, hTS.trans (Finset.subset_insert i S), hT, ?_⟩
      have hY : innerRank (fromCols (A.submatrix id (Subtype.val : T → κ))
          (A.submatrix id (Subtype.val : S → κ))) =
          innerRank (A.submatrix id (Subtype.val : T → κ)) := by
        refine le_antisymm ?_ (innerRank_le_fromCols_left _ _)
        calc _ ≤ innerRank (A.submatrix id (Subtype.val : S → κ)) :=
              innerRank_le_of_eq_submatrix _ id (Sum.elim (fun x => ⟨x.1, hTS x.2⟩) id)
                (by ext j (x | x) <;> rfl)
          _ = _ := hTS'.symm
      have hZ : innerRank (fromCols (A.submatrix id (Subtype.val : T → κ))
          (A.submatrix id (fun _ : Unit => i))) =
          innerRank (A.submatrix id (Subtype.val : T → κ)) := by
        refine le_antisymm ?_ (innerRank_le_fromCols_left _ _)
        calc _ ≤ innerRank (A.submatrix id (Subtype.val : ↥(insert i T) → κ)) :=
              innerRank_le_of_eq_submatrix _ id
                (Sum.elim (fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
                  (fun _ => ⟨i, Finset.mem_insert_self i T⟩))
                (by ext j (x | x) <;> rfl)
          _ ≤ _ := by omega
      have hRS := hR.innerRank_fromCols_fromCols_le _ _ _ hY hZ
      have h5 : innerRank (A.submatrix id (Subtype.val : ↥(insert i S) → κ)) ≤
          innerRank (A.submatrix id (Subtype.val : T → κ)) := by
        refine le_trans (innerRank_le_of_eq_submatrix _ id
          (fun x => if h : x.1 ∈ S then Sum.inl (Sum.inr ⟨x.1, h⟩) else Sum.inr ()) ?_) hRS
        ext j x
        by_cases h : x.1 ∈ S
        · simp [h]
        · have hx : x.1 = i := by
            rcases Finset.mem_insert.1 x.2 with hx | hx
            · exact hx
            · exact absurd hx h
          simp [hx, hx ▸ h]
      omega

theorem exists_full_submatrix [Fintype ι] [Fintype κ] (A : Matrix ι κ R) :
    ∃ (e : Fin (innerRank A) → ι) (g : Fin (innerRank A) → κ),
      innerRank (A.submatrix e g) = innerRank A := by
  classical
  obtain ⟨T, -, hT, hTA⟩ := hR.exists_rows A Finset.univ
  have hu : innerRank (A.submatrix (Subtype.val : ↥(Finset.univ : Finset ι) → ι) id) =
      innerRank A := innerRank_submatrix_equiv_left A (Equiv.subtypeUnivEquiv Finset.mem_univ)
  set B := A.submatrix (Subtype.val : T → ι) id
  obtain ⟨U, -, hU, hUB⟩ := hR.exists_cols B Finset.univ
  have hu' : innerRank (B.submatrix id (Subtype.val : ↥(Finset.univ : Finset κ) → κ)) =
      innerRank B :=
    innerRank_submatrix_equiv B (Equiv.refl _) (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := κ)))
  have hTc : Fintype.card (Fin (innerRank A)) = Fintype.card T := by
    rw [Fintype.card_fin, Fintype.card_coe]
    omega
  have hUc : Fintype.card (Fin (innerRank A)) = Fintype.card U := by
    rw [Fintype.card_fin, Fintype.card_coe]
    omega
  refine ⟨Subtype.val ∘ Fintype.equivOfCardEq hTc, Subtype.val ∘ Fintype.equivOfCardEq hUc, ?_⟩
  have h1 : A.submatrix (Subtype.val ∘ Fintype.equivOfCardEq hTc)
      (Subtype.val ∘ Fintype.equivOfCardEq hUc) = (B.submatrix id (Subtype.val : U → κ)).submatrix
        (Fintype.equivOfCardEq hTc) (Fintype.equivOfCardEq hUc) := rfl
  rw [h1, innerRank_submatrix_equiv]
  omega

end IsSylvesterDomain

end B0192
