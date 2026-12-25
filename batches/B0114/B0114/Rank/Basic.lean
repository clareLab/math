module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0114

open Matrix Module

variable {K L : Type*} [Field K] [Field L] {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
theorem exists_mul_eq_rank (X : Matrix m n K) :
    ∃ (W : Matrix m (Fin X.rank) K) (U : Matrix (Fin X.rank) n K), X = W * U := by
  classical
  let b : Basis (Fin X.rank) K (LinearMap.range X.mulVecLin) :=
    Module.finBasisOfFinrankEq K _ rfl
  have hmem : ∀ j, (fun i => X i j) ∈ LinearMap.range X.mulVecLin := fun j =>
    ⟨Pi.single j 1, by
      funext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  refine ⟨Matrix.of fun i c => (b c : m → K) i,
    Matrix.of fun c j => b.repr ⟨fun i => X i j, hmem j⟩ c, ?_⟩
  refine Matrix.ext fun i j => ?_
  have h := congrArg (fun v : LinearMap.range X.mulVecLin => (v : m → K) i)
    (b.sum_repr ⟨fun i => X i j, hmem j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  refine h.symm.trans ?_
  change _ = ∑ c, (b c : m → K) i * b.repr ⟨fun i => X i j, hmem j⟩ c
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [Fintype m] in
theorem rank_map_le (f : K →+* L) (X : Matrix m n K) : (X.map f).rank ≤ X.rank := by
  obtain ⟨W, U, h⟩ := exists_mul_eq_rank X
  calc (X.map f).rank = ((W * U).map f).rank := congrArg (fun Y => (Y.map f).rank) h
    _ = (W.map f * U.map f).rank := by rw [Matrix.map_mul]
    _ ≤ (W.map f).rank := rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin X.rank) := rank_le_card_width _
    _ = X.rank := Fintype.card_fin _

omit [Fintype m] in
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  have h : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin :=
    LinearMap.ext fun v => Matrix.add_mulVec _ _ _
  unfold Matrix.rank
  rw [h]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype m] in
theorem rank_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix m n K) :
    (∑ t ∈ s, A t).rank ≤ ∑ t ∈ s, (A t).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

omit [Fintype m] in
theorem exists_linearIndependent_col (X : Matrix m n K) :
    ∃ f : Fin X.rank → n, LinearIndependent K fun j => X.col (f j) := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (Set.range X.col)
  have hfin : b.Finite := (Set.finite_range _).subset hb
  let _ : Fintype b := hfin.fintype
  have hcard : Fintype.card b = X.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Subtype.range_coe, Set.finrank,
      hspan, rank_eq_finrank_span_cols]
  let e : Fin X.rank ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ k, ((e k : b) : m → K) ∈ Set.range X.col := fun k => hb (e k).2
  refine ⟨fun k => (hmem k).choose, ?_⟩
  have heq : (fun k => X.col (hmem k).choose) = fun k => ((e k : b) : m → K) :=
    funext fun k => (hmem k).choose_spec
  rw [heq]
  exact hli.comp e e.injective

theorem exists_submatrix_det_ne_zero (X : Matrix m n K) :
    ∃ (e : Fin X.rank → m) (f : Fin X.rank → n), (X.submatrix e f).det ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := exists_linearIndependent_col X
  let Y : Matrix (Fin X.rank) m K := (X.submatrix id f)ᵀ
  have hYrow : LinearIndependent K Y.row := hf
  have hY : Y.rank = X.rank := by
    rw [hYrow.rank_matrix, Fintype.card_fin]
  obtain ⟨g, hg⟩ := exists_linearIndependent_col Y
  let g' : Fin X.rank → m := fun k => g (Fin.cast hY.symm k)
  have hg' : LinearIndependent K fun k => Y.col (g' k) :=
    hg.comp _ (Fin.cast_injective _)
  let S : Matrix (Fin X.rank) (Fin X.rank) K := Y.submatrix id g'
  have hS : IsUnit S := linearIndependent_col_iff_isUnit.mp hg'
  refine ⟨g', f, ?_⟩
  have hT : X.submatrix g' f = Sᵀ := by
    ext i j
    rfl
  rw [hT, det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det S).mp hS).ne_zero

omit [Fintype m] in
theorem card_le_rank_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix m n K)
    (e : ι → m) (f : ι → n) (h : (X.submatrix e f).det ≠ 0) : Fintype.card ι ≤ X.rank := by
  rw [← rank_of_det_ne_zero h]
  exact rank_submatrix_le X e f

omit [Fintype m] in
theorem rank_add_rank_le_of_block (Y : Matrix m n K) (p : m → Prop) (q : n → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ i j, (p i ↔ ¬ q j) → Y i j = 0) :
    (Matrix.of fun i j => if p i then Y i j else 0).rank +
      (Matrix.of fun i j => if p i then 0 else Y i j).rank ≤ Y.rank := by
  set A : Matrix m n K := Matrix.of fun i j => if p i then Y i j else 0
  set B : Matrix m n K := Matrix.of fun i j => if p i then 0 else Y i j
  have hA : ∀ w, A *ᵥ w = Y *ᵥ fun j => if q j then w j else 0 := by
    intro w
    funext i
    simp only [mulVec, dotProduct, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : p i <;> by_cases hj : q j <;> simp [hi, hj, h i j]
  have hB : ∀ w, B *ᵥ w = Y *ᵥ fun j => if q j then 0 else w j := by
    intro w
    funext i
    simp only [mulVec, dotProduct, B, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : p i <;> by_cases hj : q j <;> simp [hi, hj, h i j]
  have hAle : LinearMap.range A.mulVecLin ≤ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    exact ⟨_, (hA w).symm⟩
  have hBle : LinearMap.range B.mulVecLin ≤ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    exact ⟨_, (hB w).symm⟩
  have hinf : LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨w, rfl⟩, ⟨w', hw'⟩⟩
    rw [Submodule.mem_bot]
    funext i
    by_cases hi : p i
    · have h1 := congrFun hw' i
      have h2 : (B.mulVecLin w') i = 0 := by
        simp [mulVec, dotProduct, B, hi]
      rw [← h1, h2]
      rfl
    · simp [mulVec, dotProduct, A, hi]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin)
    (LinearMap.range B.mulVecLin)
  rw [hinf, finrank_bot, add_zero] at hsum
  unfold Matrix.rank
  rw [← hsum]
  exact Submodule.finrank_mono (sup_le hAle hBle)

end B0114
