module

public import B0192.GraphRing.StabilizerAction

@[expose] public section

noncomputable section

namespace B0192

open MulAction

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}

def TreeAction.edgeGroup (T : TreeAction G) (e : T.EdgeOrbit) : Subgroup G :=
  stabilizer G e.val.1 ⊓ stabilizer G e.val.2

theorem TreeAction.edgeGroup_le (a : T.OrientedEdge) :
    T.edgeGroup a.1 ≤ stabilizer G (T.source a) := by
  rcases a with ⟨e, _ | _⟩
  · exact inf_le_left
  · exact inf_le_right

theorem TreeAction.mem_edgeGroup (a : T.OrientedEdge) (g : G) (h : g • T.source a = T.source a)
    (k : g • T.source (T.reverse a) = T.source (T.reverse a)) : g ∈ T.edgeGroup a.1 := by
  rcases a with ⟨e, _ | _⟩
  · exact ⟨h, k⟩
  · exact ⟨k, h⟩

namespace CrossedProduct

variable {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

structure VertexDiagram (T : TreeAction G) (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))) where
  vertex : ∀ x, (i x).D ≃+* (i (orbitRep G x)).D
  vertex_map : ∀ x s, vertex x ((i x).map s) =
    (i (orbitRep G x)).map (X.stabilizerConjugation T (inv_transporter_smul T x) s)
  edge : ∀ e, DivRep (X.sub (T.edgeGroup e))
  epic : ∀ e, (edge e).IsEpic
  inclusion : ∀ a : T.OrientedEdge, (edge a.1).D →+* (i (T.source a)).D
  inclusion_map : ∀ a s, inclusion a ((edge a.1).map s) =
    (i (T.source a)).map (Subring.inclusion (X.sub_mono (T.edgeGroup_le a)) s)

theorem nonempty_vertexDiagram {N : Subgroup G} [N.FiniteIndex] (hN : IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) : Nonempty (VertexDiagram T X i) := by
  have hv := fun x => (X.exists_vertexConjugation hN (T := T)
    (inv_transporter_smul T x) (hi x) (hi _)).exists
  choose v hv' using hv
  let E (e : T.EdgeOrbit) := X.coefficientRep (i e.val.1)
    (show T.edgeGroup e ≤ stabilizer G e.val.1 from inf_le_left)
  have he (e) : X.IsLinnell _ (E e) := X.isLinnell_coefficientRep _ (hi _)
  have hf (a : T.OrientedEdge) : ∃ f : (E a.1).D →+* (i (T.source a)).D,
      ∀ s, f ((E a.1).map s) =
        (i (T.source a)).map (Subring.inclusion (X.sub_mono (T.edgeGroup_le a)) s) := by
    obtain ⟨φ, hφ, -⟩ := X.existsUnique_ringEquiv_of_isLinnell hN (he a.1)
      (X.isLinnell_coefficientRep (T.edgeGroup_le a) (hi _))
    let l := (X.coefficientField (i (T.source a)) (T.edgeGroup a.1)).subtype
    exact ⟨l.comp φ.toRingHom, fun s => congrArg l (hφ s)⟩
  choose f hf' using hf
  exact ⟨v, hv', E, fun e => (he e).2.1, f, hf'⟩

namespace VertexDiagram

variable (P : VertexDiagram T X i)

abbrev E (a : T.orbitGraph.A) := (P.edge a.1).D

def flag (a : T.orbitGraph.A) : P.E a →+* (i (T.orbitGraph.src a)).D :=
  (P.vertex (T.source a)).toRingHom.comp (P.inclusion a)

theorem inclusion_eq (a : T.OrientedEdge) (s : X.sub (T.edgeGroup a.1))
    (t : X.sub (stabilizer G (T.source a))) (h : s.val = t.val) :
    P.flag a ((P.edge a.1).map s) = P.vertex _ ((i _).map t) := by
  change P.vertex _ (P.inclusion a _) = _
  rw [P.inclusion_map]
  exact congrArg (fun z => P.vertex _ ((i _).map z)) (Subtype.ext h)

theorem vertexMap_inclusion (a : T.OrientedEdge) (c : (P.edge a.1).D) :
    X.vertexMap T i (T.source a) (P.inclusion a c) =
      X.vertexMap T i (T.source (T.reverse a)) (P.inclusion (T.reverse a) c) := by
  have he : (X.vertexMap T i (T.source a)).comp (P.inclusion a) =
      (X.vertexMap T i (T.source (T.reverse a))).comp (P.inclusion (T.reverse a)) := by
    refine (P.epic a.1).ringHom_ext fun s => ?_
    have h (b : T.OrientedEdge) (z : X.sub (T.edgeGroup b.1)) :
        X.vertexMap T i (T.source b) (P.inclusion b ((P.edge b.1).map z)) =
          X.treeRingOf T i z.val := by
      rw [P.inclusion_map, X.vertexMap_apply]
      rfl
    exact (h a s).trans (h (T.reverse a) s).symm
  exact DFunLike.congr_fun he c

end VertexDiagram

end CrossedProduct

end B0192

end
