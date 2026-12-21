module

public import B0034.Basic.Minor
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

namespace B0034

open Finset Matrix B0034.Statements

variable {K : Type*} [Field K]

section General

variable {m l : Type*} [Fintype l]

theorem rank_add_le (A B : Matrix m l K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_neg [DecidableEq l] (A : Matrix m l K) : (-A).rank = A.rank := by
  have h : ∀ B : Matrix m l K, B * (-1 : Matrix l l K) = -B := fun B => by
    rw [Matrix.mul_neg, Matrix.mul_one]
  apply le_antisymm
  · rw [← h A]
    exact Matrix.rank_mul_le_left _ _
  · calc A.rank = (-A * (-1 : Matrix l l K)).rank := by rw [h, neg_neg]
      _ ≤ (-A).rank := Matrix.rank_mul_le_left _ _

theorem rank_sub_le [DecidableEq l] (A B : Matrix m l K) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  exact (rank_add_le A (-B)).trans_eq (by rw [rank_neg])

theorem rank_le_of_zero_rows (A : Matrix m l K) (s : Finset m) (h : ∀ i ∉ s, ∀ j, A i j = 0) :
    A.rank ≤ s.card := by
  refine Matrix.rank_le_card_of_support_subset A s fun i hi => ?_
  by_contra hs
  exact hi (funext fun j => h i hs j)

theorem rank_le_of_zero_cols [Fintype m] (A : Matrix m l K) (s : Finset l)
    (h : ∀ j ∉ s, ∀ i, A i j = 0) : A.rank ≤ s.card := by
  rw [← Matrix.rank_transpose]
  exact rank_le_of_zero_rows Aᵀ s fun j hj i => h j hj i

theorem rank_le_cols [Fintype m] [DecidableEq l] (A : Matrix m l K) (s : Finset l) :
    A.rank ≤ (A.submatrix id ((↑) : s → l)).rank + (A.submatrix id ((↑) : ↥sᶜ → l)).rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ s
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j, Finset.mem_compl.mpr hj⟩, rfl⟩)

theorem rank_le_rows [Fintype m] [DecidableEq m] (A : Matrix m l K) (s : Finset m) :
    A.rank ≤ (A.submatrix ((↑) : s → m) id).rank + (A.submatrix ((↑) : ↥sᶜ → m) id).rank := by
  have h := rank_le_cols Aᵀ s
  have e : ∀ t : Finset m, (Aᵀ.submatrix id ((↑) : t → m)).rank =
      (A.submatrix ((↑) : t → m) id).rank :=
    fun t => Matrix.rank_transpose (A.submatrix ((↑) : t → m) id)
  rw [Matrix.rank_transpose, e, e] at h
  exact h

theorem rank_le_block [Fintype m] [DecidableEq m] [DecidableEq l] (A : Matrix m l K)
    (R : Finset m) (S : Finset l) (h : ∀ i j, A i j ≠ 0 → i ∈ R ∧ j ∈ S) :
    A.rank ≤ (A.submatrix ((↑) : R → m) ((↑) : S → l)).rank := by
  have h1 : (A.submatrix ((↑) : ↥Rᶜ → m) id).rank ≤ 0 := by
    refine (rank_le_of_zero_rows _ ∅ fun i _ j => ?_).trans_eq Finset.card_empty
    by_contra hne
    exact Finset.mem_compl.mp i.2 (h _ _ hne).1
  have h2 : ((A.submatrix ((↑) : R → m) id).submatrix id ((↑) : ↥Sᶜ → l)).rank ≤ 0 := by
    refine (rank_le_of_zero_rows _ ∅ fun i _ j => ?_).trans_eq Finset.card_empty
    by_contra hne
    exact Finset.mem_compl.mp j.2 (h _ _ hne).2
  have h3 := rank_le_cols (A.submatrix ((↑) : R → m) id) S
  have h4 := rank_le_rows A R
  have h5 : (A.submatrix ((↑) : R → m) id).submatrix id ((↑) : S → l) =
      A.submatrix ((↑) : R → m) ((↑) : S → l) := rfl
  rw [h5] at h3
  omega

end General

variable {n : ℕ}

theorem exists_rows_indep {l : Type*} [Fintype l] (A : Matrix (Fin n) l K) (X : Finset (Fin n)) :
    ∃ R ⊆ X, R.card = (A.submatrix ((↑) : X → Fin n) id).rank ∧
      (A.submatrix ((↑) : R → Fin n) id).rank = R.card := by
  classical
  obtain ⟨b, hbX, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := K) (v := A.row)
    (linearIndepOn_empty K A.row) (Set.empty_subset (X : Set (Fin n)))
  refine ⟨b.toFinset, fun x hx => hbX (Set.mem_toFinset.mp hx), ?_, ?_⟩
  · rw [Matrix.rank_eq_finrank_span_row]
    have e1 : Set.range (A.submatrix ((↑) : X → Fin n) id).row = A.row '' (X : Set (Fin n)) := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    have e2 : Submodule.span K (A.row '' (X : Set (Fin n))) =
        Submodule.span K (Set.range fun x : b => A.row x) := by
      apply le_antisymm
      · rw [Submodule.span_le, ← Set.image_eq_range]
        exact hspan
      · apply Submodule.span_mono
        rintro _ ⟨x, rfl⟩
        exact ⟨x.1, hbX x.2, rfl⟩
    rw [e1, e2, finrank_span_eq_card hli.linearIndependent, Set.toFinset_card]
  · have hli' : LinearIndependent K (A.submatrix ((↑) : b.toFinset → Fin n) id).row :=
      hli.linearIndependent.comp (fun x : b.toFinset => (⟨x.1, Set.mem_toFinset.mp x.2⟩ : b))
        fun x y hxy => Subtype.ext (Subtype.mk.inj hxy)
    rw [hli'.rank_matrix, Fintype.card_coe]

theorem exists_cols_indep {m : Type*} [Fintype m] (A : Matrix m (Fin n) K) (Y : Finset (Fin n)) :
    ∃ S ⊆ Y, S.card = (A.submatrix id ((↑) : Y → Fin n)).rank ∧
      (A.submatrix id ((↑) : S → Fin n)).rank = S.card := by
  obtain ⟨S, hSY, h1, h2⟩ := exists_rows_indep Aᵀ Y
  have e : ∀ T : Finset (Fin n), (Aᵀ.submatrix ((↑) : T → Fin n) id).rank =
      (A.submatrix id ((↑) : T → Fin n)).rank :=
    fun T => Matrix.rank_transpose (A.submatrix id ((↑) : T → Fin n))
  exact ⟨S, hSY, h1.trans (e Y), (e S).symm.trans h2⟩

theorem exists_minor_ne_zero (A : Matrix (Fin n) (Fin n) K) (X Y : Finset (Fin n)) :
    ∃ R S : Finset (Fin n), R ⊆ X ∧ S ⊆ Y ∧
      R.card = (A.submatrix ((↑) : X → Fin n) ((↑) : Y → Fin n)).rank ∧
      S.card = R.card ∧ minor A R S ≠ 0 := by
  obtain ⟨R, hRX, h1, h2⟩ := exists_rows_indep (A.submatrix id ((↑) : Y → Fin n)) X
  obtain ⟨S, hSY, h3, h4⟩ := exists_cols_indep (A.submatrix ((↑) : R → Fin n) id) Y
  have e1 : (A.submatrix id ((↑) : Y → Fin n)).submatrix ((↑) : X → Fin n) id =
      A.submatrix ((↑) : X → Fin n) ((↑) : Y → Fin n) := rfl
  have e2 : (A.submatrix id ((↑) : Y → Fin n)).submatrix ((↑) : R → Fin n) id =
      (A.submatrix ((↑) : R → Fin n) id).submatrix id ((↑) : Y → Fin n) := rfl
  have e3 : (A.submatrix ((↑) : R → Fin n) id).submatrix id ((↑) : S → Fin n) =
      A.submatrix ((↑) : R → Fin n) ((↑) : S → Fin n) := rfl
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h4
  have hSR : S.card = R.card := by rw [h3, h2]
  refine ⟨R, S, hRX, hSY, h1, hSR, ?_⟩
  rw [minor_ne_zero_iff]
  exact ⟨hSR.symm, h4.trans hSR⟩

theorem card_le_rank_of_minor_ne_zero (A : Matrix (Fin n) (Fin n) K) {R S : Finset (Fin n)}
    (h : minor A R S ≠ 0) : R.card ≤ A.rank := by
  obtain ⟨-, h2⟩ := (minor_ne_zero_iff A R S).mp h
  rw [← h2]
  exact Matrix.rank_submatrix_le _ _ _

theorem rank_rows_of_isUnit (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) (Z : Finset (Fin n)) :
    (A.submatrix ((↑) : Z → Fin n) id).rank = Z.card := by
  have h : LinearIndependent K (A.submatrix ((↑) : Z → Fin n) id).row :=
    (Matrix.linearIndependent_rows_of_isUnit hA).comp _ Subtype.val_injective
  rw [h.rank_matrix, Fintype.card_coe]

end B0034
