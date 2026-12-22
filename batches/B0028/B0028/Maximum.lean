module

public import B0028.RestrictRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0028
open Finset Matrix B0021.Statements
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

def Bounded (S : Tensor I K) (m : ℕ) :=
  ∀ p : ModePerm, ∀ u v, (sliceMatrix (curryPerm S p) u v).rank ≤ m

theorem exists_max_rank_sliceMatrix (S : Tensor I K) :
    ∃ (m : ℕ) (p : ModePerm) (u v : I → K),
      (sliceMatrix (curryPerm S p) u v).rank = m ∧ Bounded S m := by
  classical
  let possible := fun m =>
    ∃ (p : ModePerm) (u v : I → K), (sliceMatrix (curryPerm S p) u v).rank = m
  let choices := (range (Fintype.card I + 1)).filter possible
  have inside (p : ModePerm) (u v : I → K) : (sliceMatrix (curryPerm S p) u v).rank ∈ choices :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (rank_le_card_width _)), p, u, v, rfl⟩
  have pos : choices.Nonempty := ⟨_, inside 1 0 0⟩
  obtain ⟨p, u, v, eq⟩ := (mem_filter.mp (choices.max'_mem pos)).2
  exact ⟨_, p, u, v, eq, fun q w z => le_max' _ _ (inside q w z)⟩

omit [Field K] [Fintype I] in
theorem curryPerm_trans_second (S : Tensor I K) (p : ModePerm) :
    curryPerm S (p.trans second) = fun a c b d => curryPerm S p a b c d := by
  funext a b c d
  unfold curryPerm
  congr 1
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply]
  generalize p i = j
  fin_cases j <;> rfl

omit [Field K] [Fintype I] in
theorem curryPerm_trans_third (S : Tensor I K) (p : ModePerm) :
    curryPerm S (p.trans third) = fun a d b c => curryPerm S p a b c d := by
  funext a b c d
  unfold curryPerm
  congr 1
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply]
  generalize p i = j
  fin_cases j <;> rfl

theorem Bounded.slicesRankLE {S : Tensor I K} {m : ℕ} (h : Bounded S m) (p : ModePerm) :
    SlicesRankLE (curryPerm S p) m := by
  constructor
  · rw [← curryPerm_trans_second]
    exact h _
  rw [← curryPerm_trans_third]
  exact h _

theorem Bounded.local_bound [Nonempty I] {S : Tensor I K} {m : ℕ} (h : Bounded S m) (p : ModePerm) :
    (flattening (curryPerm S p)).rank ≤ 8*m^3 := by
  have a := h p
  have ⟨b, c⟩ := h.slicesRankLE p
  simp only [rank_sliceMatrix] at a b c
  rw [rank_eq_finrank_span_cols, show 8*m^3 = 8*(m*m*m) by ring]
  exact dim_triples_le (moveFirstToLast (curryPerm S p)) m m m a b c

theorem rank_sliceMatrix_equiv (S : Tensor4 I K) (T : Tensor4 J K) (e : I ≃ J)
    (hTS : ∀ a b c d, T (e a) (e b) (e c) (e d) = S a b c d)
    (u v : I → K) : (sliceMatrix T (u ∘ e.symm) (v ∘ e.symm)).rank = (sliceMatrix S u v).rank := by
  have eq : (sliceMatrix T (u ∘ e.symm) (v ∘ e.symm)).submatrix e e = sliceMatrix S u v := by
    ext a b
    rw [submatrix_apply, sliceMatrix_apply, sliceMatrix_apply, ← Equiv.sum_comp e]
    apply sum_congr rfl
    intro c _
    rw [← Equiv.sum_comp e]
    simp only [hTS, Function.comp_apply, Equiv.symm_apply_apply]
  exact ((rank_submatrix _ e e).symm.trans (congrArg Matrix.rank eq))

theorem exists_rank_sliceMatrix_tpow (S : Tensor4 I K) (n : ℕ) (u v : I → K) :
    ∃ w z, (sliceMatrix (tpow S n) w z).rank = (sliceMatrix S u v).rank^n := by
  let scale := fun (f : I → K) (x : Fin n → I) => ∏ i, f (x i)
  have form : sliceMatrix (tpow S n) (scale u) (scale v) = kroneckerPow (sliceMatrix S u v) n := by
    ext a b
    simp only [sliceMatrix_apply, scale, tpow, kroneckerPow, of_apply, Fintype.prod_sum,
      prod_mul_distrib]
  exact ⟨_, _, (congrArg Matrix.rank form).trans (rank_kroneckerPow ..)⟩

def stack (n k : ℕ) : (Fin k → Fin n → I) ≃ (Fin (k*n) → I) :=
  (Equiv.curry (Fin k) (Fin n) I).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl I))

omit [Fintype I] in
theorem tpow_stack (S : Tensor4 I K) (n k : ℕ) (a b c d : Fin k → Fin n → I) :
    tpow S (k*n) (stack n k a) (stack n k b) (stack n k c) (stack n k d) =
      tpow (tpow S n) k a b c d := by
  unfold tpow
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  simp [stack]

end
end B0028
