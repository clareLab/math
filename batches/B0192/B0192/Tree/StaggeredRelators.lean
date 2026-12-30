module

public import B0192.GraphRing.ConjugateSubgroups
public import B0192.Tree.EdgeComplement

@[expose] public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {G : Type u} [Group G] {T : TreeAction G}

def relatorsBefore (R : ℕ → Set G) (n : ℕ) : Set G := {g | ∃ i < n, g ∈ R i}

structure IsStaggered (T : TreeAction G) (R : ℕ → Set G)
    (D : ℕ → SimpleGraph T.V) (n : ℕ) : Prop where
  le : ∀ i ≤ n, D i ≤ T.graph
  invariant : ∀ i ≤ n, ∀ g : G, ∀ {v z}, (D i).Adj v z → (D i).Adj (g • v) (g • z)
  decreasing : ∀ i < n, D (i + 1) ≤ D i
  conjugate : ∀ i < n, ∀ a ∈ R i, ∀ b ∈ R i, IsConj a b
  closed : ∀ i < n, ∀ a ∈ R i, ∀ b, IsConj a b → b ∈ R i
  nonpower : ∀ i < n, ∀ w ∈ R i, ∀ b : G, ∀ k : ℕ, 2 ≤ k → w ≠ b ^ k
  path : ∀ i < n, ∀ w ∈ R i, ∃ x y : T.V, T.graph.Adj x y ∧
    (∀ g : G, g • x = x → g • y = y → g = 1) ∧
    ((D i).deleteEdges {s(x, y)}).Reachable x (w • x) ∧
    ((D i).deleteEdges {s(y, x)}).Reachable y (w⁻¹ • y) ∧
    ¬ (D (i + 1)).Reachable x (w • x) ∧
    ∀ k ∈ relatorsBefore R i, ∃ v, k ∈ T.componentStabilizer x y v

namespace IsStaggered

variable {R : ℕ → Set G} {D : ℕ → SimpleGraph T.V} {n : ℕ}

theorem truncate (h : T.IsStaggered R D (n + 1)) : T.IsStaggered R D n where
  le i hi := h.le i (by omega)
  invariant i hi := h.invariant i (by omega)
  decreasing i hi := h.decreasing i (by omega)
  conjugate i hi := h.conjugate i (by omega)
  closed i hi := h.closed i (by omega)
  nonpower i hi := h.nonpower i (by omega)
  path i hi := h.path i (by omega)

theorem restrict (h : T.IsStaggered R D n) (H : Subgroup G)
    (r : G →* H) (hr : ∀ a : H, r a.val = a) :
    (T.compHom H.subtype).IsStaggered (fun i => H.subtype ⁻¹' R i) D n where
  le := h.le
  invariant i hi g := h.invariant i hi g.val
  decreasing := h.decreasing
  conjugate i hi a ha b hb := by
    have hc : IsConj (r a.val) (r b.val) :=
      r.map_isConj (h.conjugate i hi a.val ha b.val hb)
    rwa [hr, hr] at hc
  closed i hi a ha b hb := h.closed i hi a.val ha b.val (H.subtype.map_isConj hb)
  nonpower i hi w hw b k hk he := h.nonpower i hi w.val hw b.val k hk (by
    rw [he, Subgroup.coe_pow])
  path i hi w hw := by
    obtain ⟨x, y, he, ht, hx, hy, hn, ho⟩ := h.path i hi w.val hw
    refine ⟨x, y, he, fun g hg hg' => Subtype.ext (ht _ hg hg'), hx, hy, hn, ?_⟩
    rintro k ⟨j, hj, hk⟩
    obtain ⟨v, hv⟩ := ho k.val ⟨j, hj, hk⟩
    have hl : T.edgeComplement x y ≤ (T.compHom H.subtype).edgeComplement x y := by
      intro a b hab
      refine ⟨hab.1, ?_, ?_⟩
      · rintro ⟨g, hg, hg'⟩
        exact hab.2.1 ⟨g.val, hg, hg'⟩
      rintro ⟨g, hg, hg'⟩
      exact hab.2.2 ⟨g.val, hg, hg'⟩
    exact ⟨v, ((T.compHom H.subtype).mem_componentStabilizer x y v k).mpr
      (((T.mem_componentStabilizer x y v k.val).mp hv).mono hl)⟩

end IsStaggered

end B0192.TreeAction
