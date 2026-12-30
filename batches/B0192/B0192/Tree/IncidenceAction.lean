module

public import B0192.Tree.IncidencePotential
public import B0192.GraphRing.VertexRelators

@[expose] public section

namespace B0192.TreeAction

open SimpleGraph MulAction

universe u

variable {P : Type u} [Group P] {T : TreeAction P} {w : P} {o : T.V}
  (p : T.graph.Walk o (w • o))

def incidenceTree : TreeAction P where
  V := T.PathVertex w p.edges
  graph := incidenceGraph (T := T) (w := w) p
  isTree := incidenceGraph_isTree p
  action := inferInstance
  map_adj := by
    rintro g a b (⟨x, y, h, hn, rfl, rfl⟩ | ⟨k, x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · refine Or.inl ⟨_, _, T.map_adj g h, ?_, rfl, rfl⟩
      rintro ⟨k, hk⟩
      apply hn
      refine ⟨g⁻¹ * k, ?_⟩
      unfold coversEdge
      rw [mul_inv_rev, inv_inv, T.translateEdge_mul]
      exact hk
    · refine Or.inr ⟨g * k, x, hx, Or.inl ⟨?_, rfl⟩⟩
      rw [mul_smul]
      rfl
    refine Or.inr ⟨g * k, x, hx, Or.inr ⟨?_, rfl⟩⟩
    rw [mul_smul]
    rfl
  no_inversion := by
    rintro g a b (⟨x, y, h, _, rfl, rfl⟩ | ⟨k, x, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) he hf
    · exact T.no_inversion g h (Sum.inl.inj he) (Sum.inl.inj hf)
    · cases he
    cases he

def incidenceVertex : (incidenceTree (T := T) (w := w) p).V :=
  Sum.inr (↑(1 : P) : P ⧸ T.pathSubgroup w p.edges)

theorem stabilizer_incidenceVertex :
    stabilizer P (incidenceVertex (T := T) (w := w) p) = T.pathSubgroup w p.edges := by
  ext g
  rw [mem_stabilizer_iff]
  change Sum.inr (α := T.V) (↑(g * 1) : P ⧸ T.pathSubgroup w p.edges) = Sum.inr ↑(1 : P) ↔ _
  rw [Sum.inr.injEq, QuotientGroup.eq, mul_one, mul_one, inv_mem_iff]

theorem fixed_of_adj_incidenceVertex {z : (incidenceTree (T := T) (w := w) p).V}
    (h : (incidenceTree p).graph.Adj (incidenceVertex p) z)
    (g : P) (hg : g • z = z) : ∃ v : T.V, g • v = v := by
  rcases h with ⟨x, y, _, _, he, _⟩ | ⟨k, x, _, ⟨he, _⟩ | ⟨rfl, _⟩⟩
  · cases he
  · cases he
  exact ⟨k • x, Sum.inl.inj hg⟩

theorem relatorConclusion_of_pathSubgroup (hl : IsLocallyIndicable P)
    (ht : T.FreeOnEdges) (hp : ∀ b : P, ∀ n : ℕ, 2 ≤ n → w ≠ b ^ n)
    (hs : (p.append (T.smulWalk w p)).IsPath) {x y : T.V} (he : s(x, y) ∈ p.edges)
    (hv : let J := T.pathSubgroup w p.edges
      (T.compHom J.subtype).RelatorConclusion ⟨w, T.mem_pathSubgroup w p.edges⟩) :
    T.RelatorConclusion w := by
  let v := incidenceVertex (T := T) (w := w) p
  have hw : w ∈ stabilizer P v := by
    rw [stabilizer_incidenceVertex]
    exact T.mem_pathSubgroup w p.edges
  apply relatorConclusion_of_vertex T (incidenceTree p) w v hw
  · intro z hz g hg hgz
    obtain ⟨u, hu⟩ := fixed_of_adj_incidenceVertex p hz g.val hgz
    let B := stabilizer P v
    let r : B := ⟨_, hw⟩
    have hr (a : B) (n : ℕ) (hn : 2 ≤ n) : r ≠ a ^ n := by
      intro h
      exact hp a.val n hn (congrArg Subtype.val h)
    have hdel := relator_deletion (T := T.compHom B.subtype)
      (isLocallyIndicable_of_injective B.subtype B.subtype_injective hl)
      (w := r) hr (o := o) p hs (x := x) (y := y) he
      (fun a h₁ h₂ => Subtype.ext (ht _ _ (p.edges_subset_edgeSet he) a.val h₁ h₂))
    apply Subgroup.disjoint_def.mp (hdel.2 u) hg
    apply ((T.compHom B.subtype).mem_componentStabilizer x y u g).mpr
    change ((T.compHom B.subtype).edgeComplement x y).Reachable (g.val • u) u
    rw [hu]
    exact .refl _
  have h (B : Subgroup P) (hb : B = T.pathSubgroup w p.edges) (hm : w ∈ B) :
      (T.compHom B.subtype).RelatorConclusion ⟨w, hm⟩ := by
    subst B
    exact hv
  exact h _ (stabilizer_incidenceVertex p) hw

end B0192.TreeAction
