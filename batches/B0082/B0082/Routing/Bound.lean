module

public import B0082.Network.Distance
public import B0073.Routing.Duality

@[expose] public section

namespace B0082

open B0073 B0073.Network

namespace Network

variable (N : Network)

theorem abs_dist_sub_le (hconn : N.underlyingGraph.Connected) (s : N.V) (e : N.E) :
    |(N.underlyingGraph.dist s (N.ends e).1 : ℝ) - N.underlyingGraph.dist s (N.ends e).2| ≤ 1 := by
  by_cases he : (N.ends e).1 = (N.ends e).2
  · rw [he, sub_self, abs_zero]
    exact zero_le_one
  · have hadj := N.adj_of_ends he
    have h1 := hconn.dist_triangle (u := s) (v := (N.ends e).1) (w := (N.ends e).2)
    have h2 := hconn.dist_triangle (u := s) (v := (N.ends e).2) (w := (N.ends e).1)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj] at h1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm] at h2
    rw [abs_sub_le_iff]
    constructor
    · have : (N.underlyingGraph.dist s (N.ends e).1 : ℝ) ≤
          N.underlyingGraph.dist s (N.ends e).2 + 1 := by exact_mod_cast h2
      linarith
    · have : (N.underlyingGraph.dist s (N.ends e).2 : ℝ) ≤
          N.underlyingGraph.dist s (N.ends e).1 + 1 := by exact_mod_cast h1
      linarith

theorem mul_dist_le (hconn : N.underlyingGraph.Connected) {r : ℝ} {f : N.S → N.E → Bool → ℝ}
    (hf : N.IsMulticommodityFlow r f) (i : N.S) :
    r * N.underlyingGraph.dist (N.src i) (N.snk i) ≤ ∑ e, (f i e true + f i e false) := by
  have h := N.flow_le_of_potential hf (fun _ => 1)
    (fun i v => (N.underlyingGraph.dist (N.src i) v : ℝ))
    (fun i e => N.abs_dist_sub_le hconn (N.src i) e) i
  simpa [SimpleGraph.dist_self] using h

theorem fractionalFlowRate_le (hconn : N.underlyingGraph.Connected) {L : ℝ} (hL : 0 < L)
    (hS : 0 < Fintype.card N.S)
    (hdist : ∀ i, L ≤ N.underlyingGraph.dist (N.src i) (N.snk i)) :
    N.fractionalFlowRate ≤
      ENNReal.ofReal ((∑ e, (N.cap e : ℝ)) / (L * Fintype.card N.S)) := by
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun ⟨f, hf⟩ => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : (0 : ℝ) < L * Fintype.card N.S := mul_pos hL (by exact_mod_cast hS)
  rw [le_div_iff₀ hpos]
  have h1 : ∑ i, r * L ≤ ∑ i, ∑ e, (f i e true + f i e false) :=
    Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (hdist i) hr).trans (N.mul_dist_le hconn hf i)
  rw [Finset.sum_comm] at h1
  have h2 : ∑ e, ∑ i, (f i e true + f i e false) ≤ ∑ e, (N.cap e : ℝ) :=
    Finset.sum_le_sum fun e _ => hf.2.1 e
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  nlinarith

end Network

end B0082
