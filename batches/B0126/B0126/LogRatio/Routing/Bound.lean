module

public import B0126.LogRatio.Construction.Network
public import B0073.Routing.Duality
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

namespace B0126.LogRatio

open B0073

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem adj_earlyEnd_lateEnd (d : Demand p k) :
    (lazebnikUstimenko (codingField p k) k).Adj (earlyEnd p k d) (lateEnd p k d) := by
  unfold earlyEnd lateEnd
  split_ifs
  · exact adj_rightNeighborVertex d.1.1 _
  · exact (adj_rightNeighborVertex d.1.1 _).symm

theorem sym2_earlyEnd_lateEnd (d : Demand p k) :
    s(earlyEnd p k d, lateEnd p k d) = s(.inl d.1.1, .inr (baseRight p k d.1)) := by
  unfold earlyEnd lateEnd
  split_ifs
  · rfl
  · exact Sym2.eq_swap

variable (p k) in
abbrev deletedGraph (d : Demand p k) : SimpleGraph (BaseVertex p k) :=
  (lazebnikUstimenko (codingField p k) k).deleteEdges {s(earlyEnd p k d, lateEnd p k d)}

variable (p k) in
def basePotential (d : Demand p k) (x : BaseVertex p k) : ℕ :=
  if (deletedGraph p k d).Reachable (earlyEnd p k d) x then
    min (k + 3) ((deletedGraph p k d).dist (earlyEnd p k d) x)
  else k + 3

theorem basePotential_le (d : Demand p k) (x : BaseVertex p k) :
    basePotential p k d x ≤ k + 3 := by
  unfold basePotential
  split_ifs <;> omega

theorem basePotential_earlyEnd (d : Demand p k) : basePotential p k d (earlyEnd p k d) = 0 := by
  unfold basePotential
  rw [ite_eq_left (SimpleGraph.Reachable.refl _), SimpleGraph.dist_self]
  rfl

theorem basePotential_lateEnd (hk : 2 ≤ k) (d : Demand p k) :
    basePotential p k d (lateEnd p k d) = k + 3 := by
  unfold basePotential
  split_ifs with h
  · obtain ⟨P, hP, hlen⟩ := h.exists_path_of_dist
    have hadj := (adj_earlyEnd_lateEnd d).symm
    have hcyc : (SimpleGraph.Walk.cons hadj
        (P.mapLe (SimpleGraph.deleteEdges_le _))).IsCycle := by
      refine (SimpleGraph.Walk.cons_isCycle_iff _ hadj).mpr
        ⟨(SimpleGraph.Walk.isPath_mapLe _).mpr hP, ?_⟩
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
      intro hm
      have := P.edges_subset_edgeSet hm
      rw [SimpleGraph.mem_edgeSet, deletedGraph, SimpleGraph.deleteEdges_adj] at this
      exact this.2 (by simp [Sym2.eq_swap])
    have := (SimpleGraph.le_egirth.mp (lazebnikUstimenko_girth (codingField p k) k hk)) _ _ hcyc
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_mapLe, hlen] at this
    have h2 : 2 * ((k + 1) / 2) + 4 ≤ (deletedGraph p k d).dist (earlyEnd p k d)
        (lateEnd p k d) + 1 := by exact_mod_cast this
    omega
  · rfl

theorem basePotential_lipschitz (d : Demand p k) {x y : BaseVertex p k}
    (h : (deletedGraph p k d).Adj x y) :
    basePotential p k d y ≤ basePotential p k d x + 1 ∧
      basePotential p k d x ≤ basePotential p k d y + 1 := by
  unfold basePotential
  by_cases hx : (deletedGraph p k d).Reachable (earlyEnd p k d) x
  · have hy := hx.trans h.reachable
    rw [ite_eq_left hx, ite_eq_left hy]
    rcases h.diff_dist_adj (u := earlyEnd p k d) with e | e | e <;> omega
  · have hy : ¬(deletedGraph p k d).Reachable (earlyEnd p k d) y :=
      fun hy => hx (hy.trans h.symm.reachable)
    rw [ite_eq_right hx, ite_eq_right hy]
    omega

theorem abs_sub_le_one_of_le {a b : ℕ} (h : b ≤ a + 1 ∧ a ≤ b + 1) : |(a : ℝ) - b| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor
  · have : (a : ℝ) ≤ b + 1 := by exact_mod_cast h.2
    linarith
  · have : (b : ℝ) ≤ a + 1 := by exact_mod_cast h.1
    linarith

variable (k) in
def pathPotential (x : ℝ) (t : ℕ) : ℝ := max (x - t) (min (x + t) ((k + 3) / 2))

theorem pathPotential_zero (x : ℝ) : pathPotential k x 0 = x := by
  unfold pathPotential
  simp only [Nat.cast_zero, sub_zero, add_zero]
  exact max_eq_left (min_le_left _ _)

theorem pathPotential_pathLength {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ k + 3) :
    pathPotential k x (pathLength k) = (k + 3) / 2 := by
  have hL := le_two_mul_pathLength (k := k)
  have hL' : (k : ℝ) + 4 ≤ 2 * (pathLength k : ℝ) := by exact_mod_cast hL
  unfold pathPotential
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem abs_pathPotential_sub (x : ℝ) (t : ℕ) :
    |pathPotential k x t - pathPotential k x (t + 1)| ≤ 1 := by
  unfold pathPotential
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · push_cast
    rw [show x - t - (x - (t + 1)) = 1 by ring, abs_one]
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · push_cast
      rw [show x + t - (x + (t + 1)) = -1 by ring, abs_neg, abs_one]
    · simp

variable (p k) in
def potential (d : Demand p k) : Vertex p k → ℝ
  | .inl x => basePotential p k d x
  | .inr (.inl _) => (k + 3) / 2
  | .inr (.inr (.inl (π, t))) => pathPotential k (basePotential p k d π.1.1) (t.val + 1)
  | .inr (.inr (.inr (d', true))) => basePotential p k d (earlyEnd p k d')
  | .inr (.inr (.inr (d', false))) => basePotential p k d (lateEnd p k d')

theorem potential_pathVertex (d : Demand p k) (π : PathIndex p k) {t : ℕ}
    (ht : t ≤ pathLength k) :
    potential p k d (pathVertex p k π t) = pathPotential k (basePotential p k d π.1.1) t := by
  unfold pathVertex
  split_ifs with h0 h1
  · subst h0
    rw [pathPotential_zero]
    rfl
  · show pathPotential k _ (t - 1 + 1) = _
    rw [Nat.sub_add_cancel (by omega)]
  · have : t = pathLength k := by omega
    subst this
    rw [pathPotential_pathLength (by positivity) (by exact_mod_cast basePotential_le d _)]
    rfl

theorem abs_potential_edge_le (d : Demand p k) (e : Edge p k) :
    |potential p k d (edgeEnds p k e).1 - potential p k d (edgeEnds p k e).2| ≤
      match e with
      | .inr (.inr _) => 0
      | _ => 1 := by
  match e with
  | .inl x =>
    show |(basePotential p k d (.inl x.1.1) : ℝ) -
      basePotential p k d (.inr (baseRight p k x.1))| ≤ 1
    refine abs_sub_le_one_of_le (basePotential_lipschitz d ?_)
    rw [deletedGraph, SimpleGraph.deleteEdges_adj]
    refine ⟨adj_rightNeighborVertex x.1.1 _, ?_⟩
    rw [Set.mem_singleton_iff, sym2_earlyEnd_lateEnd, Sym2.eq_iff]
    rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · have hl : x.1.1 = d.1.1 := Sum.inl_injective h1
      have hr := congrArg (fun v => coordinate v.1 0) (Sum.inr_injective h2)
      simp only [baseRight, color_rightNeighborVertex] at hr
      have hj : x.1.2 = d.1.2 := (label p k).injective hr
      exact x.2 (by rw [show x.1 = d.1 from Prod.ext hl hj]; exact d.2)
    · exact Sum.inl_ne_inr h1
  | .inr (.inl (π, t)) =>
    show |potential p k d (pathVertex p k π t) - potential p k d (pathVertex p k π (t + 1))| ≤ 1
    rw [potential_pathVertex d π (by omega), potential_pathVertex d π (by omega)]
    exact abs_pathPotential_sub _ _
  | .inr (.inr (d', true)) =>
    show |(basePotential p k d (earlyEnd p k d') : ℝ) - basePotential p k d (earlyEnd p k d')|
      ≤ 0
    simp
  | .inr (.inr (d', false)) =>
    show |(basePotential p k d (lateEnd p k d') : ℝ) - basePotential p k d (lateEnd p k d')|
      ≤ 0
    simp

theorem flow_mul_le (hk : 2 ≤ k) {r : ℝ} {f : (network p k).S → (network p k).E → Bool → ℝ}
    (hf : (network p k).IsMulticommodityFlow r f) :
    r * ((k + 3) * Fintype.card (Demand p k)) ≤
      Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k := by
  let ℓ : Edge p k → ℝ := fun e => match e with
    | .inr (.inr _) => 0
    | _ => 1
  have hℓ : ∀ e, 0 ≤ ℓ e := fun e => by
    rcases e with x | (y | z) <;> simp [ℓ]
  have key := (network p k).flow_weak_duality_of_nonneg hf ℓ hℓ (potential p k)
    (fun d e => abs_potential_edge_le d e)
  have hsum : ∑ i : (network p k).S, (potential p k i ((network p k).snk i) -
      potential p k i ((network p k).src i)) = (k + 3) * Fintype.card (Demand p k) := by
    have : ∀ i : Demand p k,
        potential p k i (leaf p k i false) - potential p k i (leaf p k i true) = (k + 3 : ℝ) := by
      intro i
      show (basePotential p k i (lateEnd p k i) : ℝ) - basePotential p k i (earlyEnd p k i) = _
      rw [basePotential_lateEnd hk, basePotential_earlyEnd]
      push_cast
      ring
    show ∑ i : Demand p k, (potential p k i (leaf p k i false) -
      potential p k i (leaf p k i true)) = _
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hcap : ∑ e : (network p k).E, ℓ e * ((network p k).cap e : ℝ) =
      Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k := by
    show ∑ e : Edge p k, ℓ e * (1 : ℕ) = _
    simp [ℓ, Fintype.sum_sum_type]
  rw [hsum, hcap] at key
  exact key

end

end Construction

end B0126.LogRatio
