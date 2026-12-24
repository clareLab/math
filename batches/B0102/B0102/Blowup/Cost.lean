module

public import B0102.Blowup.Count
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace B0102.Blowup

open B0035.Statements

variable {V : Type*} [Fintype V] [DecidableEq V]

def commonPairs (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (N : V → V → ℝ) : ℝ :=
  ∑ i, ∑ u, ∑ j, ∑ v, N i u * N j v * (G.adjMatrix ℝ i j * H.adjMatrix ℝ u v)

omit [Fintype V] [DecidableEq V] in
theorem abs_adjMatrix_sub (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (v v' w w' : V) :
    |G.adjMatrix ℝ v v' - H.adjMatrix ℝ w w'| =
      G.adjMatrix ℝ v v' + H.adjMatrix ℝ w w' - 2 * (G.adjMatrix ℝ v v' * H.adjMatrix ℝ w w') := by
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

omit [DecidableEq V] in
theorem quad_rows (N : V → V → ℝ) (f : V → V → ℝ) :
    ∑ i, ∑ u, ∑ j, ∑ v, N i u * N j v * f i j =
      ∑ i, ∑ j, f i j * (∑ u, N i u) * (∑ v, N j v) := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by ring

omit [DecidableEq V] in
theorem quad_cols (N : V → V → ℝ) (g : V → V → ℝ) :
    ∑ i, ∑ u, ∑ j, ∑ v, N i u * N j v * g u v =
      ∑ u, ∑ v, g u v * (∑ i, N i u) * (∑ j, N j v) := by
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have e : ∀ i, ∑ j, ∑ v, N i u * N j v * g u v = ∑ v, ∑ j, N i u * N j v * g u v :=
    fun i => sum_comm
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

omit [DecidableEq V] in
theorem quad_abs (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (N : V → V → ℝ) (r c : ℝ) (hr : ∀ i, ∑ u, N i u = r) (hc : ∀ u, ∑ i, N i u = c) :
    ∑ i, ∑ u, ∑ j, ∑ v, N i u * N j v * |G.adjMatrix ℝ i j - H.adjMatrix ℝ u v| =
      r ^ 2 * ∑ i, ∑ j, G.adjMatrix ℝ i j + c ^ 2 * ∑ u, ∑ v, H.adjMatrix ℝ u v -
        2 * commonPairs G H N := by
  have e : ∀ i u j v, N i u * N j v * |G.adjMatrix ℝ i j - H.adjMatrix ℝ u v| =
      N i u * N j v * G.adjMatrix ℝ i j + N i u * N j v * H.adjMatrix ℝ u v -
        2 * (N i u * N j v * (G.adjMatrix ℝ i j * H.adjMatrix ℝ u v)) := by
    intro i u j v
    rw [abs_adjMatrix_sub]
    ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [quad_rows N fun i j => G.adjMatrix ℝ i j, quad_cols N fun u v => H.adjMatrix ℝ u v]
  simp only [hr, hc]
  have e1 : ∑ i, ∑ j, G.adjMatrix ℝ i j * r * r = r ^ 2 * ∑ i, ∑ j, G.adjMatrix ℝ i j := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e2 : ∑ u, ∑ v, H.adjMatrix ℝ u v * c * c = c ^ 2 * ∑ u, ∑ v, H.adjMatrix ℝ u v := by
    simp only [mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [e1, e2]
  rfl

theorem costPerm_blowup (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (b : ℕ)
    (σ : (V × Fin b) ≃ (V × Fin b)) :
    costPerm (blowup G b) (blowup H b) σ =
      (b : ℝ) ^ 2 * ∑ i, ∑ j, G.adjMatrix ℝ i j + (b : ℝ) ^ 2 * ∑ u, ∑ v, H.adjMatrix ℝ u v -
        2 * commonPairs G H fun i u => (fiberCount σ i u : ℝ) := by
  rw [← quad_abs G H (fun i u => (fiberCount σ i u : ℝ)) b b
    (fun i => by exact_mod_cast sum_fiberCount_row σ i) (sum_fiberCount_col σ)]
  unfold costPerm
  simp only [adjMatrix_blowup]
  rw [sum_eq_sum_fiberCount σ fun i u => ∑ x' : V × Fin b,
    |G.adjMatrix ℝ i x'.1 - H.adjMatrix ℝ u (σ x').1|]
  refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  rw [sum_eq_sum_fiberCount σ fun j v => |G.adjMatrix ℝ i j - H.adjMatrix ℝ u v|, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem four_products {r0 r1 r2 r3 c : ℝ} (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) (h3 : 0 ≤ r3)
    (h0' : r0 ≤ c) (h1' : r1 ≤ c) (h2' : r2 ≤ c) (h3' : r3 ≤ c)
    (hs : r0 + r1 + r2 + r3 = 3 * c) : 4 * (r0 * r1 + r2 * r3) ≤ 5 * c ^ 2 := by
  nlinarith [sq_nonneg (r0 - r1), sq_nonneg (r2 - r3),
    mul_nonneg (show 0 ≤ r0 + r1 - c by linarith) (show 0 ≤ 2 * c - r0 - r1 by linarith)]

end B0102.Blowup
