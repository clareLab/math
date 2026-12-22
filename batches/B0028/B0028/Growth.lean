module

public import B0028.Flatten
public import B0028.ThreeWay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace B0028
open Finset Matrix B0021.Statements
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

def moveFirstToLast (S : Tensor4 I K) (j k l i : I) := S i j k l

def sliceMatrix (S : Tensor4 I K) (u v : I → K) : Matrix I I K :=
  Matrix.of fun i j => contract2 (moveFirstToLast S) u v j i

theorem sliceMatrix_apply (S : Tensor4 I K) (u v : I → K) (a b : I) :
    sliceMatrix S u v a b = ∑ c, u c * ∑ d, v d * S a b c d := by
  simp only [sliceMatrix, of_apply, contract2, linComb, moveFirstToLast, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

theorem rank_sliceMatrix (S : Tensor4 I K) (u v : I → K) :
    (sliceMatrix S u v).rank = dim K (contract2 (moveFirstToLast S) u v) := by
  rw [rank_eq_finrank_span_cols]
  rfl

def second : ModePerm := Equiv.swap 1 2
def third : ModePerm := (Equiv.swap 1 2).trans (Equiv.swap 1 3)

omit [Field K] [Fintype I] in
theorem curryPerm_second (S : Tensor I K) :
    curryPerm S second = fun a b c d => curryPerm S 1 a c b d := by
  funext a b c d
  unfold curryPerm
  congr 1
  funext i
  fin_cases i <;> rfl

omit [Field K] [Fintype I] in
theorem curryPerm_third (S : Tensor I K) :
    curryPerm S third = fun a b c d => curryPerm S 1 a c d b := by
  funext a b c d
  unfold curryPerm
  congr 1
  funext i
  fin_cases i <;> rfl

def IsBasicPerm (p : ModePerm) := p = 1 ∨ p = second ∨ p = third

theorem IsBasicPerm.rank {p : ModePerm} (h : IsBasicPerm p) (S : Tensor I K) :
    (flattening (curryPerm S p)).rank ≤ (flattening (curryPerm S 1)).rank := by
  rcases h with rfl|rfl|rfl
  · exact le_rfl
  · rw [curryPerm_second]
    exact (flattening (curryPerm S 1)).rank_submatrix_le id
      (fun z : I × I × I => (z.2.1, z.1, z.2.2))
  rw [curryPerm_third]
  exact (flattening (curryPerm S 1)).rank_submatrix_le id (fun z : I × I × I => (z.2.1, z.2.2, z.1))

theorem bound [Nonempty I] (S : Tensor I K) (m : ℕ)
    (hlow : ∀ p : ModePerm, IsBasicPerm p → ∀ u v, (sliceMatrix (curryPerm S p) u v).rank ≤ m) :
    (flattening (curryPerm S 1)).rank ≤ 8*m^3 := by
  simp only [rank_sliceMatrix] at hlow
  have two := hlow second (.inr (.inl rfl))
  have three := hlow third (.inr (.inr rfl))
  rw [curryPerm_second] at two
  rw [curryPerm_third] at three
  rw [rank_eq_finrank_span_cols, show 8*m^3 = 8*(m*m*m) by ring]
  exact dim_triples_le (moveFirstToLast (curryPerm S 1)) m m m (hlow 1 (.inl rfl)) two three

private theorem eight_mul_lt_pow {R n : ℕ} :
    0 < R → 8*((R^n)^2-1)^3 < R^(6*n+3) := by
  intro hR
  by_cases hR1 : R = 1
  · simp [hR1]
  have lt : ((R^n)^2-1)^3 < ((R^n)^2)^3 :=
    Nat.pow_lt_pow_left (Nat.sub_lt (by positivity) (by decide)) (by decide)
  have h8 : 8 ≤ R^3 := Nat.pow_le_pow_left (show 2 ≤ R by omega) 3
  calc
    _ < 8*((R^n)^2)^3 := Nat.mul_lt_mul_of_pos_left lt (by decide)
    _ ≤ R^3*((R^n)^2)^3 := Nat.mul_le_mul_right _ h8
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring

theorem exists_sliceMatrix_rank_ge [Nonempty I] (S : Tensor I K) (n : ℕ) (pos : 0 < n) :
    ∃ p : ModePerm, IsBasicPerm p ∧ ∃ u v,
      ((flattening (curryPerm S 1)).rank^n)^2 ≤
        (sliceMatrix (curryPerm (tensorPower S (6*n+3)) p) u v).rank := by
  let R := (flattening (curryPerm S 1)).rank
  by_cases hR0 : R = 0
  · refine ⟨1, .inl rfl, 0, 0, ?_⟩
    change (R^n)^2 ≤ _
    simp [hR0, Nat.ne_of_gt pos]
  by_contra! hlt
  have le := bound (tensorPower S (6*n+3)) ((R^n)^2-1)
    (fun p hp u v => Nat.le_sub_one_of_lt (hlt p hp u v))
  rw [curryPerm_tensorPower, rank_flattening_tpow] at le
  exact (eight_mul_lt_pow (n := n) (Nat.pos_of_ne_zero hR0)).not_ge le

end
end B0028
