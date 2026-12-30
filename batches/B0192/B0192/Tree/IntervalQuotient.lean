module

public import B0192.Tree.VertexQuotient
public import B0192.Tree.IntervalAction
public import B0192.Tree.RelatorDeletion
public import B0192.CrossedProduct.Transfer

public section

namespace B0192.TreeAction.IntervalCover

open MulAction SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P} (Y : T.IntervalCover)

theorem adjacent_level {i : ℤ} {v : T.V} {y : Y.tree.V}
    (h : Y.tree.graph.Adj (Y.vertex i v) y) :
    ∃ (j : ℤ) (z : T.V), (j = i + 1 ∨ i = j + 1) ∧ y = Y.vertex j z := by
  obtain ⟨j, z, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := h
  · have he : i = j := congrArg Sigma.fst ha
    exact ⟨j + 1, z, Or.inl (by omega), hb⟩
  have he : i = j + 1 := congrArg Sigma.fst ha
  exact ⟨j, z, Or.inr he, hb⟩

theorem le_edgeComplement (K : Subgroup P) (j : ℤ) {x y : T.V}
    (h : ¬ (Y.graph j).Adj x y) :
    Y.graph j ≤ (T.compHom K.subtype).edgeComplement x y := by
  have hh (g : K) (hg : (Y.graph j).Adj (g.val • x) (g.val • y)) : False := by
    have hu := Y.invariant j g.val⁻¹ hg
    rw [inv_smul_smul, inv_smul_smul] at hu
    exact h hu
  intro a b hab
  refine ⟨Y.le j hab, ?_, ?_⟩
  · rintro ⟨g, rfl, rfl⟩
    exact hh g hab
  rintro ⟨g, rfl, rfl⟩
  exact hh g hab.symm

theorem vertexKernel_trivial_on_edges (hl : IsLocallyIndicable P)
    (ht : ∀ x y, T.graph.Adj x y → ∀ g : P, g • x = x → g • y = y → g = 1)
    (w : ℤ → P) (v : ℤ → T.V) (hw : ∀ i, w i • Y.vertex i (v i) = Y.vertex i (v i))
    (hn : ∀ i (a : P) (n : ℕ), 2 ≤ n → w i ≠ a ^ n)
    (p : ∀ i, T.graph.Walk (v i) (w i • v i))
    (hs : ∀ i, ((p i).append (T.smulWalk (w i) (p i))).IsPath)
    (he : ∀ i j, j = i + 1 ∨ i = j + 1 →
      ∃ x y, s(x, y) ∈ (p i).edges ∧ ¬ (Y.graph j).Adj x y) :
    ∀ i y, Y.tree.graph.Adj (Y.vertex i (v i)) y →
      ∀ g ∈ Y.tree.vertexKernel w (fun k => Y.vertex k (v k)) (Y.vertex i (v i)),
        g • y = y → g = 1 := by
  intro i y hy g hg hgy
  obtain ⟨j, z, hj, rfl⟩ := Y.adjacent_level hy
  obtain ⟨a, b, hab, ha⟩ := he i j hj
  let K := stabilizer P (Y.vertex i (v i))
  let r : K := ⟨_, hw i⟩
  have hr (k : K) (n : ℕ) (h : 2 ≤ n) : r ≠ k ^ n := by
    intro heq
    exact hn i k.val n h (congrArg Subtype.val heq)
  have hc : T.graph.Adj a b := (p i).edges_subset_edgeSet hab
  have hf (k : K) (hx : k.val • a = a) (hy : k.val • b = b) : k = 1 :=
    Subtype.ext (ht _ _ hc _ hx hy)
  have hu := relator_deletion (T := T.compHom K.subtype)
    (isLocallyIndicable_of_injective K.subtype K.subtype_injective hl)
    (w := r) hr (o := v i) (p i) (hs i) (x := a) (y := b) hab hf
  rw [Y.tree.vertexKernel_eq w _ hw (fun i j k => Y.vertex_orbit i j _ _ k) i] at hg
  obtain ⟨k, hk, rfl⟩ := hg
  have hh := (Y.mem_stabilizer_vertex_iff j z k.val).mp hgy
  have hm := ((T.compHom K.subtype).mem_componentStabilizer a b z k).mpr
    (hh.mono (Y.le_edgeComplement K j ha))
  exact congrArg Subtype.val (Subgroup.disjoint_def.mp (hu.2 z) hk hm)


end B0192.TreeAction.IntervalCover
