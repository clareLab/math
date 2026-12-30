module

public import B0192.GraphRing.IncidenceMatrix

public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {U : DivRep (X.treeRing T i)}
  {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {μ : Type*} [Fintype μ] [DecidableEq μ]
  {H : Subgroup (⊤ : Subgroup G)} {x : μ → T.V} {v w : I → T.V}
  {s : ∀ j, ι j → X.homogeneousUnits ⊤}
  {P Q : Matrix μ (Σ j, ι j) (X.subgroupRing H)}

theorem hasIncidenceRankFormula_treeRing (hi : ∀ v, (i v).IsEpic)
    (hu : U.IsUniversal) (hr : IsSylvesterDomain (X.treeRing T i))
    (ht : T.IsEdgeTransversal v w)
    (hp : ∀ a j b, X.IsIncidenceEntry H (x a) ((X.degree ⊤ (s j b) : G) • v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, X.IsIncidenceEntry H (x a) ((X.degree ⊤ (s j b) : G) • w j) (Q a ⟨j, b⟩))
    (h₀ : ∀ j, v j = w j → ∀ a b, Q a ⟨j, b⟩ = 0) :
    HasIncidenceRankFormula (X.degree ⊤) (X.unitHom (X.treeRep T i U))
      (fun j => endpointStabilizer T (v j) (w j))
      ((X.incidenceMatrix T i s P).map U.map + (X.incidenceMatrix T i s Q).map U.map)
      ((X.incidenceMatrix T i s Q).map U.map) := by
  let E (j : I) := endpointStabilizer T (v j) (w j)
  let F (j : I) := unitClosure (X.degree ⊤) (X.unitHom (X.treeRep T i U)) (E j)
  choose l hl using fun j => X.exists_edgeMap U (v j) (E j) inf_le_left
  let f (j : I) : F j →+* X.treeRing T i := (X.vertexMap T i (v j)).comp (l j)
  have he : (X.incidenceMatrix T i s P).map U.map + (X.incidenceMatrix T i s Q).map U.map =
      (X.incidenceMatrix T i s P + X.incidenceMatrix T i s Q).map U.map := by
    ext a b
    exact (map_add U.map _ _).symm
  rw [he]
  refine hasIncidenceRankFormula_of_derivation hu hr f hl _ _ ?_
  intro g j z hz
  rcases ht.1 j with h | h
  · refine ⟨0, 0, fun _ => 0, fun a b => by simp, fun k a => by simp, ?_⟩
    ext a ⟨k, b⟩ : 1
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.mul_diagonal,
      Matrix.zero_mul, Matrix.zero_apply, Matrix.map_apply, Matrix.map_apply]
    by_cases hkj : k = j
    · subst k
      simp [incidenceMatrix, h₀ j h]
    · simp [hkj]
  have hc (u : X.homogeneousUnits ⊤) (hu : X.degree ⊤ u ∈ E j) :
      z * (X.homogeneousRep g u : Module.End ℤ U.D) =
        (X.homogeneousRep g u : Module.End ℤ U.D) * z := by
    let a : F j := ⟨_, unit_mem_unitClosure _ _ hu⟩
    have hh := hz a
    change z * leftMultiplication U.D (U.map (X.vertexMap T i (v j) (l j a))) =
      leftMultiplication U.D (U.map (X.vertexMap T i (v j) (l j a))) * z at hh
    rw [hl] at hh
    exact hh
  obtain ⟨δ, p, hd, hv, hd', hj, hk⟩ := X.exists_edge_derivation hi ht j h g z hc
  refine ⟨δ, diagonal (fun a => p (x a)), fun k => p (v k), hd,
    fun k a => hv _ (l k a), ?_⟩
  exact incidenceMatrix_derivation hp hq g δ p hd' j z hj hk

end B0192.CrossedProduct
