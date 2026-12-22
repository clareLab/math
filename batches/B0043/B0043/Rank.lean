module

public import B0043.Basic
public import B0028.Kronecker
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace B0043

open Finset Matrix Function Module Statements

variable {p : ℕ} {K F I J m n : Type*}

theorem rank_map [Field K] [Field F] [Fintype m] [Fintype n] (f : K →+* F) (A : Matrix m n K) :
    (A.map f).rank = A.rank := by
  obtain ⟨P, U, V, h₁, h₂⟩ := B0028.exists_rank_factorization A
  have a : P.map f * (U.map f * A.map f) = A.map f := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h₁]
  have b : U.map f * A.map f * V.map f = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h₂, Matrix.map_one f (map_zero f) (map_one f)]
  refine le_antisymm ?_ ?_
  · rw [← a]
    exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans_eq (Fintype.card_fin _))
  · have h := (rank_mul_le_left (U.map f * A.map f) (V.map f)).trans (rank_mul_le_right _ _)
    rwa [b, rank_one, Fintype.card_fin] at h

theorem rank_add_le [Field K] [Fintype m] [Fintype n] (A B : Matrix m n K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [rank_eq_finrank_span_cols (A + B), rank_eq_finrank_span_cols A,
    rank_eq_finrank_span_cols B]
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  rw [col_add, Pi.add_apply]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨c, rfl⟩) (Submodule.subset_span ⟨c, rfl⟩)

theorem rank_sum_le {τ : Type*} [Field K] [Fintype m] [Fintype n] (s : Finset τ)
    (A : τ → Matrix m n K) : (∑ t ∈ s, A t).rank ≤ ∑ t ∈ s, (A t).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [sum_insert ht, sum_insert ht]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem exists_rows [Field F] [Fintype m] [Fintype n] (A : Matrix m n F) {r : ℕ}
    (hr : A.rank = r) : ∃ e : Fin r → m, LinearIndependent F (fun t => A (e t)) := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent F (Set.range A.row)
  have : Fintype b := ((Set.finite_range A.row).subset hb).fintype
  have card : Fintype.card b = r := by
    rw [← hr, rank_eq_finrank_span_row, ← hspan, ← finrank_span_eq_card hli, Subtype.range_coe]
  choose f hf using fun x : b => hb x.2
  let g := Fintype.equivFinOfCardEq card
  refine ⟨fun t => f (g.symm t), ?_⟩
  rw [show (fun t => A (f (g.symm t))) = (fun x : b => (x : n → F)) ∘ g.symm from
    funext fun t => hf (g.symm t)]
  exact hli.comp _ g.symm.injective

theorem exists_minor [Field F] [Fintype m] [Fintype n] (A : Matrix m n F) :
    ∃ (e₁ : Fin A.rank → m) (e₂ : Fin A.rank → n), (A.submatrix e₁ e₂).det ≠ 0 := by
  classical
  obtain ⟨e₁, h₁⟩ := exists_rows A rfl
  have hB : (A.submatrix e₁ id).rank = A.rank := by
    rw [(show LinearIndependent F (A.submatrix e₁ id).row from h₁).rank_matrix, Fintype.card_fin]
  obtain ⟨e₂, h₂⟩ := exists_rows (A.submatrix e₁ id)ᵀ (by rw [rank_transpose, hB])
  refine ⟨e₁, e₂, ?_⟩
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  exact linearIndependent_col_iff_isUnit.mp h₂

theorem le_rank_of_minor [Field F] [Fintype m] [Fintype n] (A : Matrix m n F) {r : ℕ}
    (e₁ : Fin r → m) (e₂ : Fin r → n) (h : (A.submatrix e₁ e₂).det ≠ 0) : r ≤ A.rank := by
  have h' := rank_of_det_ne_zero h
  rw [Fintype.card_fin] at h'
  exact h'.symm.le.trans (rank_submatrix_le A e₁ e₂)

theorem exists_mul_mul_eq_one {Λ : Type*} [Field K] [Fintype m] [Fintype n] [Fintype Λ]
    [DecidableEq Λ] (C : Matrix m n K) (h : Fintype.card Λ ≤ C.rank) :
    ∃ (X : Matrix Λ m K) (Y : Matrix n Λ K), X * C * Y = 1 := by
  obtain ⟨_, U, V, _, one⟩ := B0028.exists_rank_factorization C
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (h.trans_eq (Fintype.card_fin C.rank).symm)
  refine ⟨U.submatrix e id, V.submatrix id e, ?_⟩
  ext a b
  change (U * C * V) (e a) (e b) = _
  rw [one]
  simp [Matrix.one_apply, e.injective.eq_iff]

theorem single_one_eq_prod [CommSemiring K] [DecidableEq I] {M : ℕ} (A y : Fin M → I) :
    (Pi.single A 1 : (Fin M → I) → K) y = ∏ t, (Pi.single (A t) 1 : I → K) (y t) := by
  by_cases h : y = A
  · subst h
    simp
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h
  rw [Pi.single_apply, ite_eq_right h]
  exact Eq.symm (prod_eq_zero (mem_univ t) (by rw [Pi.single_apply, ite_eq_right ht]))

theorem sliceMatrix_tensorPower [Field K] [Fintype I] [DecidableEq I] (X : Tensor p I K)
    (i j : Fin p) (u : Fin p → I → K) (M : ℕ) :
    sliceMatrix (tensorPower X M) i j (fun k y => ∏ t, u k (y t)) =
      B0028.kroneckerPow (sliceMatrix X i j u) M := by
  ext A B
  have hv : update (update (fun k y => ∏ t, u k (y t)) i (Pi.single A 1)) j (Pi.single B 1) =
      fun k y => ∏ t, update (update u i (Pi.single (A t) 1)) j (Pi.single (B t) 1) k (y t) := by
    funext k y
    simp only [update_apply]
    split_ifs <;> first | exact single_one_eq_prod _ _ | rfl
  simp only [sliceMatrix, B0028.kroneckerPow, of_apply]
  rw [hv, contract_tensorPower]

theorem rank_flattening_tensorPower [Field K] [Fintype I] (X : Tensor p I K) (k : Fin p)
    (n : ℕ) : (flattening (tensorPower X n) k).rank = (flattening X k).rank ^ n := by
  have h : flattening (tensorPower X n) k = (B0028.kroneckerPow (flattening X k) n).submatrix
      (Equiv.refl _) (Equiv.piComm fun _ _ => I) := by
    ext a r
    simp only [flattening, tensorPower, B0028.kroneckerPow, submatrix_apply, of_apply,
      Equiv.refl_apply]
    refine prod_congr rfl fun t _ => congrArg X (funext fun l => ?_)
    rcases eq_or_ne l k with rfl | hl
    · simp [Equiv.funSplitAt_symm_apply]
    · simp [Equiv.funSplitAt_symm_apply, hl]
  rw [h, rank_submatrix, B0028.rank_kroneckerPow]

private theorem funSplitAt_symm_congr {β : Type*} {i l : Fin p} (h : l ≠ i) (a a' : β)
    (r : {l // l ≠ i} → β) :
    (Equiv.funSplitAt i β).symm (a, r) l = (Equiv.funSplitAt i β).symm (a', r) l := by
  simp [Equiv.funSplitAt_symm_apply, h]

theorem rank_flattening_le [Field K] [Fintype I] [Fintype J] {S : Tensor p I K}
    {T : Tensor p J K} {i j k : Fin p} (h : RestrictsAfterMerging j k S T) (hj : i ≠ j)
    (hk : i ≠ k) : (flattening T i).rank ≤ (flattening S i).rank := by
  classical
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨b₀⟩⟩
  · exact (rank_le_card_height _).trans (by simp)
  obtain ⟨H, A, hT⟩ := h
  rcases isEmpty_or_nonempty I with hI | ⟨⟨c₀⟩⟩
  · have h0 : flattening T i = 0 := by
      ext a r
      rw [flattening, of_apply, hT]
      exact sum_eq_zero fun x _ => (IsEmpty.false (x i)).elim
    rw [h0, rank_zero]
    exact Nat.zero_le _
  have key : flattening T i = of (fun a c => A i a c) * (flattening S i * of fun r r' =>
      H ((Equiv.funSplitAt i J).symm (b₀, r') j, (Equiv.funSplitAt i J).symm (b₀, r') k)
        ((Equiv.funSplitAt i I).symm (c₀, r) j, (Equiv.funSplitAt i I).symm (c₀, r) k) *
      ∏ l ∈ ({j, k}ᶜ : Finset (Fin p)).erase i,
        A l ((Equiv.funSplitAt i J).symm (b₀, r') l) ((Equiv.funSplitAt i I).symm (c₀, r) l)) := by
    ext a r'
    rw [flattening, of_apply, hT]
    simp only [Matrix.mul_apply, of_apply, flattening, mul_sum]
    rw [← (Equiv.funSplitAt i I).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
    rw [← mul_prod_erase _ _ (by simp [hj, hk] : i ∈ ({j, k}ᶜ : Finset (Fin p)))]
    have hprod : ∏ l ∈ ({j, k}ᶜ : Finset (Fin p)).erase i,
        A l ((Equiv.funSplitAt i J).symm (a, r') l) ((Equiv.funSplitAt i I).symm (c, r) l) =
        ∏ l ∈ ({j, k}ᶜ : Finset (Fin p)).erase i,
          A l ((Equiv.funSplitAt i J).symm (b₀, r') l) ((Equiv.funSplitAt i I).symm (c₀, r) l) :=
      prod_congr rfl fun l hl => by
        rw [funSplitAt_symm_congr (ne_of_mem_erase hl) a b₀ r',
          funSplitAt_symm_congr (ne_of_mem_erase hl) c c₀ r]
    have hyi : (Equiv.funSplitAt i J).symm (a, r') i = a := by simp [Equiv.funSplitAt_symm_apply]
    have hxi : (Equiv.funSplitAt i I).symm (c, r) i = c := by simp [Equiv.funSplitAt_symm_apply]
    rw [hyi, hxi, hprod, funSplitAt_symm_congr hj.symm a b₀ r',
      funSplitAt_symm_congr hk.symm a b₀ r', funSplitAt_symm_congr hj.symm c c₀ r,
      funSplitAt_symm_congr hk.symm c c₀ r]
    ring
  rw [key]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

theorem exists_max_sliceMatrix [Field F] [Fintype I] [DecidableEq I] (X : Tensor p I F)
    (hp : 2 ≤ p) : ∃ (i j : Fin p) (w : Fin p → I → F), i ≠ j ∧
      SliceMatrixRankLE X (sliceMatrix X i j w).rank := by
  let S := {r | ∃ i j : Fin p, i ≠ j ∧ ∃ w : Fin p → I → F, (sliceMatrix X i j w).rank = r}
  have hb : BddAbove S := ⟨Fintype.card I, by
    rintro _ ⟨i, j, -, w, rfl⟩
    exact rank_le_card_height _⟩
  obtain ⟨i, j, hij, w, hw⟩ := Nat.sSup_mem (s := S)
    ⟨_, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], 0, rfl⟩ hb
  exact ⟨i, j, w, hij, fun i' j' h w' => (le_csSup hb ⟨i', j', h, w', rfl⟩).trans_eq hw.symm⟩

theorem one_le_rank_sliceMatrix [Field F] [Fintype I] [DecidableEq I] {X : Tensor p I F}
    {i j : Fin p} {w : Fin p → I → F} (hij : i ≠ j)
    (hX : SliceMatrixRankLE X (sliceMatrix X i j w).rank)
    (x : Fin p → I) (hx : X x ≠ 0) : 1 ≤ (sliceMatrix X i j w).rank := by
  have h : sliceMatrix X i j (fun k => Pi.single (x k) 1) (x i) (x j) = X x := by
    rw [sliceMatrix, of_apply, update_eq_self, update_eq_self, contract_single]
  refine le_trans ?_ (hX i j hij fun k => Pi.single (x k) 1)
  refine le_rank_of_minor _ (fun _ : Fin 1 => x i) (fun _ => x j) ?_
  rwa [det_fin_one, submatrix_apply, h]

end B0043
