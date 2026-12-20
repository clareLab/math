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

def columns (S : Quad I K) (j k l i : I) := S i j k l

def cut (S : Quad I K) (u v : I → K) : Matrix I I K :=
  Matrix.of fun i j => view (columns S) u v j i

theorem cut_apply (S : Quad I K) (u v : I → K) (a b : I) :
    cut S u v a b = ∑ c, u c * ∑ d, v d * S a b c d := by
  simp only [cut, of_apply, view, mix, columns, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem cut_rank (S : Quad I K) (u v : I → K) :
    (cut S u v).rank = dim K (view (columns S) u v) := by
  rw [rank_eq_finrank_span_cols]
  rfl

def second : Frame := Equiv.swap 1 2
def third : Frame := (Equiv.swap 1 2).trans (Equiv.swap 1 3)

omit [Field K] [Fintype I] in
theorem read_second (S : Tensor I K) :
    read S second = fun a b c d => read S 1 a c b d := by
  funext a b c d
  unfold read
  congr 1
  funext i
  fin_cases i <;> rfl

omit [Field K] [Fintype I] in
theorem read_third (S : Tensor I K) :
    read S third = fun a b c d => read S 1 a c d b := by
  funext a b c d
  unfold read
  congr 1
  funext i
  fin_cases i <;> rfl

def Primary (p : Frame) := p = 1 ∨ p = second ∨ p = third

theorem Primary.rank {p : Frame} (h : Primary p) (S : Tensor I K) :
    (flat (read S p)).rank ≤ (flat (read S 1)).rank := by
  rcases h with rfl|rfl|rfl
  · exact le_rfl
  · rw [read_second]
    exact (flat (read S 1)).rank_submatrix_le id
      (fun z : I × I × I => (z.2.1, z.1, z.2.2))
  rw [read_third]
  exact (flat (read S 1)).rank_submatrix_le id (fun z : I × I × I => (z.2.1, z.2.2, z.1))

theorem bound [Nonempty I] (S : Tensor I K) (m : ℕ)
    (low : ∀ p : Frame, Primary p → ∀ u v, (cut (read S p) u v).rank ≤ m) :
    (flat (read S 1)).rank ≤ 8*m^3 := by
  simp only [cut_rank] at low
  have two := low second (.inr (.inl rfl))
  have three := low third (.inr (.inr rfl))
  rw [read_second] at two
  rw [read_third] at three
  rw [rank_eq_finrank_span_cols, show 8*m^3 = 8*(m*m*m) by ring]
  exact product (columns (read S 1)) m m m (low 1 (.inl rfl)) two three

private theorem beats {R n : ℕ} :
    0 < R → 8*((R^n)^2-1)^3 < R^(6*n+3) := by
  intro positive
  by_cases one : R = 1
  · simp [one]
  have lt : ((R^n)^2-1)^3 < ((R^n)^2)^3 :=
    Nat.pow_lt_pow_left (Nat.sub_lt (by positivity) (by decide)) (by decide)
  have room : 8 ≤ R^3 := Nat.pow_le_pow_left (show 2 ≤ R by omega) 3
  calc
    _ < 8*((R^n)^2)^3 := Nat.mul_lt_mul_of_pos_left lt (by decide)
    _ ≤ R^3*((R^n)^2)^3 := Nat.mul_le_mul_right _ room
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring

theorem extract [Nonempty I] (S : Tensor I K) (n : ℕ) (pos : 0 < n) :
    ∃ p : Frame, Primary p ∧ ∃ u v,
      ((flat (read S 1)).rank^n)^2 ≤ (cut (read (tensorPower S (6*n+3)) p) u v).rank := by
  let R := (flat (read S 1)).rank
  by_cases zero : R = 0
  · refine ⟨1, .inl rfl, 0, 0, ?_⟩
    change (R^n)^2 ≤ _
    simp [zero, Nat.ne_of_gt pos]
  by_contra! no
  have le := bound (tensorPower S (6*n+3)) ((R^n)^2-1)
    (fun p hp u v => Nat.le_sub_one_of_lt (no p hp u v))
  rw [read_power, rank_repeat] at le
  exact (beats (n := n) (Nat.pos_of_ne_zero zero)).not_ge le

end
end B0028
