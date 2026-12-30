module

public import B0192.Criteria.Incidence.Rank
public import B0192.Criteria.Incidence.VertexEntry
public import B0192.Criteria.LocalDescent.Theorems

public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {U : DivRep (X.treeRing T i)}
  {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ j, Fintype (ι j)] {μ : Type*} [Fintype μ]
  {r : μ → T.V} {v w : I → T.V} {P Q : Matrix μ (Σ j, ι j) (X.treeRing T i)}

theorem isBlockIncidenceRank_treeRing
    (hg : ∀ M : Subgroup G, M.FG → ∃ N : Subgroup M, N.FiniteIndex ∧ IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) (hu : U.IsUniversal)
    (ht : T.IsEdgeTransversal v w)
    (hp : ∀ a j b, IsVertexEntry T X i (r a) (v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, IsVertexEntry T X i (r a) (w j) (Q a ⟨j, b⟩))
    (h₀ : ∀ j, v j = w j → ∀ a b, Q a ⟨j, b⟩ = 0) :
    IsBlockIncidenceRank (fun j => (X.coefficientField (X.treeRep T i U)
      (stabilizer G (v j) ⊓ stabilizer G (w j))).subtype) (P.map U.map) (Q.map U.map) := by
  classical
  have hr := ((localGraphDescent G K T X hg).2 i hi).1
  have hs := hasIncidenceRankFormula_of_vertexEntries
    (fun v => (hi v).2.1) hu hr ht hp hq h₀
  let D := X.treeRep T i U
  let A (j : I) := stabilizer G (v j) ⊓ stabilizer G (w j)
  let F (j : I) := unitClosure (X.degree ⊤) (X.unitHom D) (endpointStabilizer T (v j) (w j))
  have he : F = fun j => X.coefficientField D (A j) := by
    funext j
    have hh : endpointStabilizer T (v j) (w j) = (A j).subgroupOf ⊤ := by
      ext g
      rfl
    unfold F
    rw [hh]
    exact X.unitClosure_eq_coefficientField D le_top
  let B (E : I → Subfield U.D) :=
    IsBlockIncidenceRank (fun j => (E j).subtype) (P.map U.map) (Q.map U.map)
  exact (congrArg B he).mp hs.minimizers


end B0192.CrossedProduct
