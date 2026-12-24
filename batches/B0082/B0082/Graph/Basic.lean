module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Topology.UnitInterval

@[expose] public section

namespace B0082

abbrev IsEdgeWeight {V : Type} (G : SimpleGraph V) (w : V → V → ℝ) : Prop :=
  ∀ u v, G.Adj u v → 0 < w u v ∧ w u v = w v u

noncomputable def dartWalkLength {V : Type} {G : SimpleGraph V} (w : V → V → ℝ) {u v : V}
    (p : G.Walk u v) : ℝ :=
  (p.darts.map fun d => w d.fst d.snd).sum

noncomputable def weightedDist {V : Type} (G : SimpleGraph V) (w : V → V → ℝ) (u v : V) : ℝ :=
  ⨅ p : G.Walk u v, dartWalkLength w p

open Classical in
noncomputable def metricGraphDist {V : Type} (G : SimpleGraph V) (w : V → V → ℝ)
    (p q : G.Dart × unitInterval) : ℝ :=
  let a := w p.1.fst p.1.snd
  let b := w q.1.fst q.1.snd
  let s : ℝ := p.2
  let t : ℝ := q.2
  let D := weightedDist G w
  let route := min
    (min (a * s + D p.1.fst q.1.fst + b * t) (a * s + D p.1.fst q.1.snd + b * (1 - t)))
    (min (a * (1 - s) + D p.1.snd q.1.fst + b * t)
      (a * (1 - s) + D p.1.snd q.1.snd + b * (1 - t)))
  if p.1 = q.1 then min (a * |s - t|) route
  else if p.1 = q.1.symm then min (a * |s - (1 - t)|) route
  else route

end B0082
