module

public import B0192.GraphRing.VertexEntry
public import B0192.GraphRing.EdgeVariation

public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix VertexDiagram

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {S : Type*} [Ring S] {x y : T.V} {a : X.treeRing T i}

theorem IsVertexEntry.derivation (ha : IsVertexEntry T X i x y a)
    (f : X.treeRing T i →+* S) (δ : X.treeRing T i →+ S) (p : T.V → S)
    (hd : ∀ a b, δ (a * b) = δ a * f b + f a * δ b)
    (hv : ∀ v b, δ (X.vertexMap T i v b) =
      p v * f (X.vertexMap T i v b) - f (X.vertexMap T i v b) * p v)
    (hu : ∀ (u : X.homogeneousUnits ⊤) (v : T.V),
      let b := X.treeRingOf T i (X.homogeneousValue u)
      δ b = p ((X.degree ⊤ u : G) • v) * f b - f b * p v) :
    δ a = p x * f a - f a * p y := by
  rcases ha with rfl | ⟨h, c, hc⟩
  · simp
  have he : a = (↑(frame T X i x)⁻¹ : X.treeRing T i) *
      X.vertexMap T i (orbitRep G y) c * frame T X i y := by
    rw [← hc]
    simp [mul_assoc]
  have hx := hu (X.vertexLift T x)⁻¹ (orbitRep G y)
  have hy := hu (X.vertexLift T y) y
  have hs : (X.degree ⊤ (X.vertexLift T x)⁻¹ : G) • orbitRep G y = x := by
    change X.totalDegree (X.vertexLift T x)⁻¹ • orbitRep G y = x
    rw [map_inv, h, ← X.vertexLift_smul T x, inv_smul_smul]
  have ht : (X.degree ⊤ (X.vertexLift T y) : G) • y = orbitRep G y :=
    X.vertexLift_smul T y
  let b := (↑(frame T X i x)⁻¹ : X.treeRing T i)
  let d := (frame T X i y : X.treeRing T i)
  dsimp only at hx hy
  rw [hs] at hx
  rw [ht] at hy
  change δ b = p x * f b - f b * p (orbitRep G y) at hx
  change δ d = p (orbitRep G y) * f d - f d * p y at hy
  rw [he]
  change δ (b * X.vertexMap T i (orbitRep G y) c * d) =
    p x * f (b * X.vertexMap T i (orbitRep G y) c * d) -
      f (b * X.vertexMap T i (orbitRep G y) c * d) * p y
  rw [hd, hd, hx, hy, hv]
  simp only [map_mul, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

variable {U : DivRep (X.treeRing T i)}
  {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {μ : Type*} [Fintype μ] [DecidableEq μ]
  {r : μ → T.V} {v w : I → T.V} {P Q : Matrix μ (Σ j, ι j) (X.treeRing T i)}

theorem hasIncidenceRankFormula_of_vertexEntries (hi : ∀ v, (i v).IsEpic)
    (hu : U.IsUniversal) (hr : IsSylvesterDomain (X.treeRing T i))
    (ht : T.IsEdgeTransversal v w)
    (hp : ∀ a j b, IsVertexEntry T X i (r a) (v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, IsVertexEntry T X i (r a) (w j) (Q a ⟨j, b⟩))
    (h₀ : ∀ j, v j = w j → ∀ a b, Q a ⟨j, b⟩ = 0) :
    HasIncidenceRankFormula (X.degree ⊤) (X.unitHom (X.treeRep T i U))
      (fun j => endpointStabilizer T (v j) (w j)) (P.map U.map + Q.map U.map) (Q.map U.map) := by
  let E (j : I) := endpointStabilizer T (v j) (w j)
  let F (j : I) := unitClosure (X.degree ⊤) (X.unitHom (X.treeRep T i U)) (E j)
  choose l hl using fun j => X.exists_edgeMap U (v j) (E j) inf_le_left
  let f (j : I) : F j →+* X.treeRing T i := (X.vertexMap T i (v j)).comp (l j)
  have he : P.map U.map + Q.map U.map = (P + Q).map U.map := by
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
      simp [h₀ j h]
    · simp [hkj]
  have hc (u : X.homogeneousUnits ⊤) (ha : X.degree ⊤ u ∈ E j) :
      z * (X.homogeneousRep g u : Module.End ℤ U.D) =
        (X.homogeneousRep g u : Module.End ℤ U.D) * z := by
    let a : F j := ⟨_, unit_mem_unitClosure _ _ ha⟩
    have hh := hz a
    change z * leftMultiplication U.D (U.map (X.vertexMap T i (v j) (l j a))) =
      leftMultiplication U.D (U.map (X.vertexMap T i (v j) (l j a))) * z at hh
    rw [hl] at hh
    exact hh
  obtain ⟨δ, p, hd, hv, hd', hj, hk⟩ := X.exists_edge_derivation hi ht j h g z hc
  refine ⟨δ, diagonal (fun a => p (r a)), fun k => p (v k), hd,
    fun k a => hv _ (l k a), ?_⟩
  ext a ⟨k, b⟩ : 1
  rw [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply,
    Matrix.map_apply]
  simp only [Matrix.add_apply, map_add]
  rw [(hp a k b).derivation g δ p hd hv hd', (hq a k b).derivation g δ p hd hv hd']
  by_cases hkj : k = j
  · subst k
    rw [ite_eq_left rfl, ← hj, mul_sub, mul_add, add_mul]
    abel
  · rw [ite_eq_right hkj, mul_zero, zero_add, hk k hkj, mul_add, add_mul]
    abel

end B0192.CrossedProduct
