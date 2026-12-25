module

public import B0082.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

@[expose] public section

namespace B0082

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} (w : V → V → ℝ)

theorem dartWalkLength_nil (u : V) : dartWalkLength w (Walk.nil : G.Walk u u) = 0 := rfl

theorem dartWalkLength_cons {u v x : V} (h : G.Adj u v) (p : G.Walk v x) :
    dartWalkLength w (Walk.cons h p) = w u v + dartWalkLength w p := by
  simp [dartWalkLength]

theorem dartWalkLength_append {u v x : V} (p : G.Walk u v) (q : G.Walk v x) :
    dartWalkLength w (p.append q) = dartWalkLength w p + dartWalkLength w q := by
  simp [dartWalkLength, Walk.darts_append]

variable {w}

theorem dartWalkLength_reverse (hw : IsEdgeWeight G w) {u v : V}
    (p : G.Walk u v) : dartWalkLength w p.reverse = dartWalkLength w p := by
  unfold dartWalkLength
  rw [Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  show w d.snd d.fst = w d.fst d.snd
  exact ((hw _ _ d.adj).2).symm

theorem dartWalkLength_nonneg (hw : IsEdgeWeight G w) {u v : V}
    (p : G.Walk u v) : 0 ≤ dartWalkLength w p := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
  exact (hw _ _ d.adj).1.le

theorem dartWalkLength_bypass_le [DecidableEq V]
    (hw : IsEdgeWeight G w) {u v : V} (p : G.Walk u v) :
    dartWalkLength w p.bypass ≤ dartWalkLength w p := by
  refine ((Walk.darts_bypass_sublist_darts p).map _).sum_le_sum fun x hx => ?_
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
  exact (hw _ _ d.adj).1.le

theorem exists_dartWalkLength_lt_of_not_isPath [DecidableEq V]
    (hw : IsEdgeWeight G w) :
    ∀ {u v : V} (p : G.Walk u v), ¬p.IsPath →
      ∃ q : G.Walk u v, dartWalkLength w q < dartWalkLength w p
  | _, _, .nil, h => absurd Walk.IsPath.nil h
  | u, _, .cons h p, hnp => by
    by_cases hp : p.IsPath
    · have hu : u ∈ p.support := by
        by_contra hu
        exact hnp ((Walk.cons_isPath_iff h p).mpr ⟨hp, hu⟩)
      refine ⟨p.dropUntil u hu, ?_⟩
      have h1 := dartWalkLength_append w (p.takeUntil u hu) (p.dropUntil u hu)
      rw [Walk.take_spec] at h1
      rw [dartWalkLength_cons]
      linarith [dartWalkLength_nonneg hw (p.takeUntil u hu), (hw _ _ h).1]
    · obtain ⟨q, hq⟩ := exists_dartWalkLength_lt_of_not_isPath hw p hp
      refine ⟨Walk.cons h q, ?_⟩
      rw [dartWalkLength_cons, dartWalkLength_cons]
      linarith

theorem bddBelow_dartWalkLength (hw : IsEdgeWeight G w) (u v : V) :
    BddBelow (Set.range fun p : G.Walk u v => dartWalkLength w p) :=
  ⟨0, by
    rintro _ ⟨p, rfl⟩
    exact dartWalkLength_nonneg hw p⟩

theorem weightedDist_le (hw : IsEdgeWeight G w) {u v : V}
    (p : G.Walk u v) : weightedDist G w u v ≤ dartWalkLength w p :=
  ciInf_le (bddBelow_dartWalkLength hw u v) p

theorem weightedDist_nonneg (hw : IsEdgeWeight G w)
    (hG : G.Connected) (u v : V) : 0 ≤ weightedDist G w u v :=
  have : Nonempty (G.Walk u v) := hG.preconnected u v
  le_ciInf fun p => dartWalkLength_nonneg hw p

theorem exists_isPath_dartWalkLength_eq [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath ∧ dartWalkLength w p = weightedDist G w u v := by
  classical
  let S := G.finsetWalkLengthLT (Fintype.card V) u v
  have hmem : ∀ q : G.Walk u v, q.bypass ∈ S := fun q =>
    mem_finsetWalkLengthLT_iff.mpr (Walk.bypass_isPath q).length_lt
  have hne : S.Nonempty := ⟨_, hmem (Nonempty.some (hG.preconnected u v))⟩
  obtain ⟨p, _, hp⟩ := S.exists_min_image (dartWalkLength w) hne
  have hle : ∀ q : G.Walk u v, dartWalkLength w p ≤ dartWalkLength w q := fun q =>
    (hp _ (hmem q)).trans (dartWalkLength_bypass_le hw q)
  refine ⟨p.bypass, Walk.bypass_isPath p, le_antisymm ?_ (weightedDist_le hw _)⟩
  have : Nonempty (G.Walk u v) := ⟨p⟩
  exact (dartWalkLength_bypass_le hw p).trans (le_ciInf hle)

theorem isPath_of_dartWalkLength_eq (hw : IsEdgeWeight G w)
    {u v : V} (p : G.Walk u v) (h : dartWalkLength w p = weightedDist G w u v) : p.IsPath := by
  classical
  by_contra hp
  obtain ⟨q, hq⟩ := exists_dartWalkLength_lt_of_not_isPath hw p hp
  linarith [weightedDist_le hw q]

theorem weightedDist_self (hw : IsEdgeWeight G w)
    (hG : G.Connected) (u : V) : weightedDist G w u u = 0 :=
  le_antisymm (weightedDist_le hw Walk.nil) (weightedDist_nonneg hw hG u u)

theorem weightedDist_comm [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (u v : V) : weightedDist G w u v = weightedDist G w v u := by
  obtain ⟨p, -, hp⟩ := exists_isPath_dartWalkLength_eq hw hG u v
  obtain ⟨q, -, hq⟩ := exists_isPath_dartWalkLength_eq hw hG v u
  refine le_antisymm ?_ ?_
  · rw [← hq, ← dartWalkLength_reverse hw q]
    exact weightedDist_le hw _
  · rw [← hp, ← dartWalkLength_reverse hw p]
    exact weightedDist_le hw _

theorem weightedDist_triangle [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (u v x : V) :
    weightedDist G w u x ≤ weightedDist G w u v + weightedDist G w v x := by
  obtain ⟨p, -, hp⟩ := exists_isPath_dartWalkLength_eq hw hG u v
  obtain ⟨q, -, hq⟩ := exists_isPath_dartWalkLength_eq hw hG v x
  rw [← hp, ← hq, ← dartWalkLength_append]
  exact weightedDist_le hw _

theorem weightedDist_le_of_adj (hw : IsEdgeWeight G w)
    {u v : V} (h : G.Adj u v) : weightedDist G w u v ≤ w u v := by
  have := weightedDist_le hw (Walk.cons h Walk.nil)
  rwa [dartWalkLength_cons, dartWalkLength_nil, add_zero] at this

end B0082
