module

public import B0162.LucasParity
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0162

open Finset Matrix

section Rank

variable {m' n' F : Type*} [Fintype m'] [Fintype n'] [Field F]

omit [Fintype m'] in
theorem rank_add_le_add (A B : Matrix m' n' F) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype m'] in
theorem rank_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix m' n' F) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (rank_add_le_add _ _).trans (Nat.add_le_add_left ih _)

end Rank

variable {l : ℕ}

theorem card_kSubset (l k : ℕ) : Fintype.card (KSubset l k) = l.choose k := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem sum_kSubset_subset (k : ℕ) (U : Finset (Fin l)) :
    ∑ K : KSubset l k, (if K.1 ⊆ U then (1 : ZMod 2) else 0) =
      ((U.card.choose k : ℕ) : ZMod 2) := by
  have h : (univ.filter fun K : KSubset l k => K.1 ⊆ U).card = (U.powersetCard k).card := by
    refine Finset.card_bij (fun K _ => K.1) ?_ ?_ ?_
    · intro K hK
      exact mem_powersetCard.2 ⟨(mem_filter.1 hK).2, K.2⟩
    · intro K _ K' _ h
      exact Subtype.ext h
    · intro S hS
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
      exact ⟨⟨S, h2⟩, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩
  rw [sum_boole, h, card_powersetCard]

def subsetDiagonal (q k : ℕ) (K : KSubset l k) : Matrix (KSubset l q) (KSubset l q) (ZMod 2) :=
  diagonal fun S => if K.1 ⊆ S.1 then 1 else 0

theorem sum_subsetDiagonal_apply (q k : ℕ) (M : Matrix (KSubset l q) (KSubset l q) (ZMod 2))
    (S T : KSubset l q) :
    (∑ K : KSubset l k, subsetDiagonal q k K * M * subsetDiagonal q k K) S T =
      M S T * (((S.1 ∩ T.1).card.choose k : ℕ) : ZMod 2) := by
  rw [Matrix.sum_apply, ← sum_kSubset_subset, mul_sum]
  refine sum_congr rfl fun K _ => ?_
  simp only [subsetDiagonal, mul_diagonal, diagonal_mul, subset_inter_iff]
  by_cases hS : K.1 ⊆ S.1 <;> by_cases hT : K.1 ⊆ T.1 <;> simp [hS, hT]

theorem card_inter_lt {q : ℕ} {S T : KSubset l q} (h : S ≠ T) : (S.1 ∩ T.1).card < q := by
  have h1 : (S.1 ∩ T.1).card ≤ q := (card_le_card inter_subset_left).trans_eq S.2
  refine lt_of_le_of_ne h1 fun he => h ?_
  have e1 : S.1 ∩ T.1 = S.1 := eq_of_subset_of_card_le inter_subset_left (by rw [S.2, he])
  have e2 : S.1 ⊆ T.1 := e1 ▸ inter_subset_right
  exact Subtype.ext (eq_of_subset_of_card_le e2 (by rw [S.2, T.2]))

theorem card_le_rank_mul_choose (a l : ℕ) {M : Matrix (KSubset l (2 * 2 ^ a - 1))
    (KSubset l (2 * 2 ^ a - 1)) (ZMod 2)} (hM : IsCompletion (intersectionMatrix l (2 ^ a)) M) :
    l.choose (2 * 2 ^ a - 1) ≤ M.rank * l.choose (2 ^ a - 1) := by
  classical
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h1 : (1 : Matrix (KSubset l (2 * 2 ^ a - 1)) (KSubset l (2 * 2 ^ a - 1)) (ZMod 2)) =
      ∑ K : KSubset l (2 ^ a - 1), subsetDiagonal _ _ K * M * subsetDiagonal _ _ K := by
    ext S T
    rw [sum_subsetDiagonal_apply, Matrix.one_apply]
    by_cases hST : S = T
    · subst hST
      have hd : M S S = 1 := hM S S 1 (by simp [intersectionMatrix])
      rw [ite_eq_left rfl, hd, inter_self, S.2, cast_choose_diagonal_sub_one, mul_one]
    · rw [ite_eq_right hST]
      by_cases hc : (S.1 ∩ T.1).card = 2 ^ a - 1
      · have hz : M S T = 0 := hM S T 0 (by simp [intersectionMatrix, hST, hc])
        rw [hz, zero_mul]
      · have hlt := card_inter_lt hST
        rw [cast_choose_sub_one_eq_zero a _ (by omega) hc, mul_zero]
  have h2 := congrArg Matrix.rank h1
  rw [Matrix.rank_one, Fintype.card_finset_len, Fintype.card_fin] at h2
  rw [h2]
  refine (rank_sum_le _ _).trans ?_
  refine (sum_le_sum fun K _ => ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))).trans ?_
  exact le_of_eq (by rw [sum_const, card_univ, card_kSubset, smul_eq_mul, mul_comm])

theorem minRank_le_choose (a l : ℕ) :
    minRank (intersectionMatrix l (2 ^ a)) ≤ l.choose (2 ^ a) := by
  classical
  let W : Matrix (KSubset l (2 * 2 ^ a - 1)) (KSubset l (2 ^ a)) (ZMod 2) :=
    Matrix.of fun S K => if K.1 ⊆ S.1 then 1 else 0
  have hW : ∀ S T, (W * Wᵀ) S T = (((S.1 ∩ T.1).card.choose (2 ^ a) : ℕ) : ZMod 2) := by
    intro S T
    rw [Matrix.mul_apply, ← sum_kSubset_subset]
    refine sum_congr rfl fun K _ => ?_
    simp only [W, Matrix.of_apply, transpose_apply, subset_inter_iff]
    by_cases hS : K.1 ⊆ S.1 <;> by_cases hT : K.1 ⊆ T.1 <;> simp [hS, hT]
  have hc : IsCompletion (intersectionMatrix l (2 ^ a)) (W * Wᵀ) := by
    intro S T x h
    rw [hW]
    by_cases hST : S = T
    · subst hST
      have h' : intersectionMatrix l (2 ^ a) S S = some 1 := by simp [intersectionMatrix]
      obtain rfl := Option.some.inj (h'.symm.trans h)
      rw [inter_self, S.2, cast_choose_diagonal]
    · by_cases hc : (S.1 ∩ T.1).card = 2 ^ a - 1
      · have h' : intersectionMatrix l (2 ^ a) S T = some 0 := by
          simp [intersectionMatrix, hST, hc]
        obtain rfl := Option.some.inj (h'.symm.trans h)
        rw [hc, Nat.choose_eq_zero_of_lt (Nat.sub_lt (Nat.two_pow_pos a) one_pos), Nat.cast_zero]
      · have h' : intersectionMatrix l (2 ^ a) S T = none := by
          simp [intersectionMatrix, hST, hc]
        exact absurd (h'.symm.trans h) (by simp)
  refine (minRank_le hc).trans ((rank_mul_le_left _ _).trans ?_)
  exact (rank_le_card_width W).trans_eq (card_kSubset l (2 ^ a))

end B0162
