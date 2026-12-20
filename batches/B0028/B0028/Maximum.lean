module

public import B0028.Thin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0028
open Finset Matrix B0021.Statements
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

def Bounded (S : Tensor I K) (m : ℕ) :=
  ∀ p : Frame, ∀ u v, (cut (read S p) u v).rank ≤ m

theorem peak (S : Tensor I K) :
    ∃ (m : ℕ) (p : Frame) (u v : I → K), (cut (read S p) u v).rank = m ∧ Bounded S m := by
  classical
  let possible := fun m => ∃ (p : Frame) (u v : I → K), (cut (read S p) u v).rank = m
  let choices := (range (Fintype.card I + 1)).filter possible
  have inside (p : Frame) (u v : I → K) : (cut (read S p) u v).rank ∈ choices :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (rank_le_card_width _)), p, u, v, rfl⟩
  have pos : choices.Nonempty := ⟨_, inside 1 0 0⟩
  obtain ⟨p, u, v, eq⟩ := (mem_filter.mp (choices.max'_mem pos)).2
  exact ⟨_, p, u, v, eq, fun q w z => le_max' _ _ (inside q w z)⟩

omit [Field K] [Fintype I] in
theorem switch_two (S : Tensor I K) (p : Frame) :
    read S (p.trans second) = fun a c b d => read S p a b c d := by
  funext a b c d
  unfold read
  congr 1
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply]
  generalize p i = j
  fin_cases j <;> rfl

omit [Field K] [Fintype I] in
theorem switch_three (S : Tensor I K) (p : Frame) :
    read S (p.trans third) = fun a d b c => read S p a b c d := by
  funext a b c d
  unfold read
  congr 1
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply]
  generalize p i = j
  fin_cases j <;> rfl

theorem Bounded.small {S : Tensor I K} {m : ℕ} (h : Bounded S m) (p : Frame) :
    Small (read S p) m := by
  constructor
  · rw [← switch_two]
    exact h _
  rw [← switch_three]
  exact h _

theorem Bounded.local_bound [Nonempty I] {S : Tensor I K} {m : ℕ} (h : Bounded S m) (p : Frame) :
    (flat (read S p)).rank ≤ 8*m^3 := by
  have a := h p
  have ⟨b, c⟩ := h.small p
  simp only [cut_rank] at a b c
  rw [rank_eq_finrank_span_cols, show 8*m^3 = 8*(m*m*m) by ring]
  exact product (columns (read S p)) m m m a b c

theorem cut_rank_equiv (S : Quad I K) (T : Quad J K) (e : I ≃ J)
    (same : ∀ a b c d, T (e a) (e b) (e c) (e d) = S a b c d)
    (u v : I → K) : (cut T (u ∘ e.symm) (v ∘ e.symm)).rank = (cut S u v).rank := by
  have eq : (cut T (u ∘ e.symm) (v ∘ e.symm)).submatrix e e = cut S u v := by
    ext a b
    rw [submatrix_apply, cut_apply, cut_apply, ← Equiv.sum_comp e]
    apply sum_congr rfl
    intro c _
    rw [← Equiv.sum_comp e]
    simp only [same, Function.comp_apply, Equiv.symm_apply_apply]
  exact ((rank_submatrix _ e e).symm.trans (congrArg Matrix.rank eq))

theorem multiply (S : Quad I K) (n : ℕ) (u v : I → K) :
    ∃ w z, (cut (repeatQ S n) w z).rank = (cut S u v).rank^n := by
  let scale := fun (f : I → K) (x : Fin n → I) => ∏ i, f (x i)
  have form : cut (repeatQ S n) (scale u) (scale v) = parallel (cut S u v) n := by
    ext a b
    simp only [cut_apply, scale, repeatQ, parallel, of_apply, Fintype.prod_sum, prod_mul_distrib]
  exact ⟨_, _, (congrArg Matrix.rank form).trans (parallel_rank ..)⟩

def stack (n k : ℕ) : (Fin k → Fin n → I) ≃ (Fin (k*n) → I) :=
  (Equiv.curry (Fin k) (Fin n) I).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl I))

omit [Fintype I] in
theorem stack_power (S : Quad I K) (n k : ℕ) (a b c d : Fin k → Fin n → I) :
    repeatQ S (k*n) (stack n k a) (stack n k b) (stack n k c) (stack n k d) =
      repeatQ (repeatQ S n) k a b c d := by
  unfold repeatQ
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  simp [stack]

end
end B0028
