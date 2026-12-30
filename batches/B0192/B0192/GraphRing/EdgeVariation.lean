module

public import B0192.GraphRing.IncidenceEntry

@[expose] public section

namespace B0192

universe u

open MulAction

variable {G : Type u} [Group G] {T : TreeAction G} {I : Type*}

def TreeAction.IsEdgeTransversal (T : TreeAction G) (v w : I → T.V) : Prop :=
  (∀ j, v j = w j ∨ T.graph.Adj (v j) (w j)) ∧
  ∀ j k, T.graph.Adj (v j) (w j) → ∀ g : G,
    (g • v j = v k ∧ g • w j = w k) ∨ (g • v j = w k ∧ g • w j = v k) → j = k

namespace CrossedProduct

variable {K : Type u} [DivisionRing K] (X : CrossedProduct K G)
  {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))} {v w : I → T.V}

def endpointStabilizer (T : TreeAction G) (v w : T.V) : Subgroup (⊤ : Subgroup G) :=
  stabilizer (⊤ : Subgroup G) v ⊓ stabilizer (⊤ : Subgroup G) w

noncomputable def homogeneousRep {S : Type*} [Ring S] (f : X.treeRing T i →+* S) :
    X.homogeneousUnits ⊤ →* Sˣ :=
  (Units.map ((f.comp (X.treeRingOf T i)).comp (X.sub ⊤).subtype).toMonoidHom).comp
    (X.homogeneousUnits ⊤).subtype

theorem exists_edge_derivation (hi : ∀ x, (i x).IsEpic)
    (ht : T.IsEdgeTransversal v w) (j : I) (hj : T.graph.Adj (v j) (w j))
    {S : Type*} [Ring S] (f : X.treeRing T i →+* S) (z : S)
    (hz : ∀ u : X.homogeneousUnits ⊤, X.degree ⊤ u ∈ endpointStabilizer T (v j) (w j) →
      z * (X.homogeneousRep f u : S) = (X.homogeneousRep f u : S) * z) :
    ∃ (δ : X.treeRing T i →+ S) (p : T.V → S),
      (∀ a b, δ (a * b) = δ a * f b + f a * δ b) ∧
      (∀ x a, δ (X.vertexMap T i x a) =
        p x * f (X.vertexMap T i x a) - f (X.vertexMap T i x a) * p x) ∧
      (∀ (u : X.homogeneousUnits ⊤) (x : T.V),
        let a := X.treeRingOf T i (X.homogeneousValue u)
        δ a = p ((X.degree ⊤ u : G) • x) * f a - f a * p x) ∧
      p (v j) - p (w j) = z ∧ ∀ k, k ≠ j → p (v k) = p (w k) := by
  let d := (⊤ : Subgroup G).subtype.comp (X.degree ⊤)
  obtain ⟨p, hp, ho, hc⟩ := exists_edge_potential T d (X.homogeneousRep f) hj z
    (fun u h h' => hz u ⟨h, h'⟩)
  obtain ⟨δ, hd, hv, hu⟩ := X.exists_treeRing_derivation f hi p hc
  refine ⟨δ, p, hd, hv, hu, hp, fun k hk => ?_⟩
  rcases ht.1 k with h | h
  · rw [h]
  apply ho _ _ h
  · rintro ⟨u, h⟩
    exact hk (ht.2 j k hj (d u) (.inl h)).symm
  · rintro ⟨u, h⟩
    exact hk (ht.2 j k hj (d u) (.inr h)).symm

end CrossedProduct

end B0192
