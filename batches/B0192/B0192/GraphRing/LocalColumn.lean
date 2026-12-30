module

public import B0192.GraphRing.IncomingCoefficient

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct.VertexDiagram

open MulAction InvolutiveGraph Finsupp

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (P : VertexDiagram T X i) (o : T.V)

open Matrix

variable {μ κ : Type} [Fintype κ]

def IsEdgeColumn (T : TreeAction G) (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))) (x : μ → T.V)
    (v : μ → X.treeRing T i) : Prop :=
  ∃ (e : T.EdgeOrbit) (p r : μ → X.treeRing T i),
    (∀ y, IsVertexEntry T X i (x y) (T.source (e, false)) (p y)) ∧
    (∀ y, IsVertexEntry T X i (x y) (T.source (e, true)) (r y)) ∧
    ∀ y, v y = p y + r y

def HasLocalColumn (T : TreeAction G) (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))) (x : μ → T.V)
    (A : Matrix μ κ (X.treeRing T i)) : Prop :=
  ∃ (v : T.V) (b : κ → X.treeRing T i), (∃ j, IsUnit (b j)) ∧
    ∀ y, IsVertexEntry T X i (x y) v (∑ j, A y j * b j)

namespace Representation

variable {P o} (q : P.Representation o)

def applyVector (m : P.Fiber o o) : X.treeRing T i →+ P.Fiber o o :=
  AddMonoidHom.mk' (fun s => q.map s m) (fun _ _ => by rw [map_add]; rfl)

theorem hasLocalColumn [Finite T.EdgeOrbit] {x : μ → T.V}
    (A : Matrix μ κ (X.treeRing T i))
    (hA : ∀ j, IsEdgeColumn T X i x (fun y => A y j))
    (m : κ → P.Fiber o o) (hm : ∃ j, m j ≠ 0)
    (hz : ∀ (w : P.Word), w ≠ [] → ∀ y,
      q.component w (x y) (∑ j, q.applyVector (m j) (A y j)) = 0) :
    HasLocalColumn T X i x A := by
  choose e p r hp hr he using hA
  obtain ⟨w, a, b, hw, hb, hs, hv, hc⟩ := q.exists_incoming_coefficient e m hm
  let v := T.source (T.reverse a)
  let t := (frame T X i (T.source a) : X.treeRing T i)
  have h (y : μ) (j : κ) (d : T.OrientedEdge) (hd : e j = d.1) (s : X.treeRing T i)
      (hs' : IsVertexEntry T X i (x y) (T.source d) s) :
      IsVertexEntry T X i (x y) v
        (s * b j - q.component w (x y) (q.applyVector (m j) s) * t) := by
    change IsVertexEntry T X i (x y) v (s * b j - q.component w (x y) (q.map s (m j)) * t)
    rw [q.component_mul w hs', mul_assoc]
    by_cases hda : d = a
    · rw [show q.component w (T.source d) (m j) * t = b j from (hc d j hd).1 hda, sub_self]
      exact IsVertexEntry.zero
    rw [(hc d j hd).2 hda, zero_mul, mul_zero, sub_zero]
    by_cases hj : b j = 0
    · rw [hj, mul_zero]; exact IsVertexEntry.zero
    have hh : d = T.reverse a := by
      have hh := hd.symm.trans (hs j hj)
      rcases d with ⟨d, k⟩
      rcases a with ⟨a, l⟩
      change d = a at hh
      subst d
      cases k <;> cases l
      · exact (hda rfl).elim
      · rfl
      · rfl
      · exact (hda rfl).elim
    rw [hh] at hs'
    exact hs'.mul (hv j)
  refine ⟨v, b, hb, fun y => ?_⟩
  have hh (j) : IsVertexEntry T X i (x y) v
      (A y j * b j - q.component w (x y) (q.applyVector (m j) (A y j)) * t) := by
    rw [show A y j = _ from he j y, add_mul, map_add, map_add, add_mul, add_sub_add_comm]
    exact (h y j (e j, false) rfl _ (hp j y)).add (h y j (e j, true) rfl _ (hr j y))
  have hl := IsVertexEntry.sum Finset.univ _ (fun j _ => hh j)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, hz w hw y, zero_mul, sub_zero] at hl
  exact hl

end Representation

end B0192.CrossedProduct.VertexDiagram

end
