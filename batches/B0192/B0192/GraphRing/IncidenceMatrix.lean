module

public import B0192.GraphRing.EdgeVariation

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  (T : TreeAction G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))
  {I : Type*} {ι : I → Type*} {μ : Type*}
  {H : Subgroup (⊤ : Subgroup G)}

noncomputable def incidenceMatrix (s : ∀ j, ι j → X.homogeneousUnits ⊤)
    (P : Matrix μ (Σ j, ι j) (X.subgroupRing H)) : Matrix μ (Σ j, ι j) (X.treeRing T i) :=
  Matrix.of fun a b => X.treeRingOf T i ((P a b).val * X.homogeneousValue (s b.1 b.2))

variable {X T i} {x : μ → T.V} {v w : I → T.V}
  {s : ∀ j, ι j → X.homogeneousUnits ⊤}
  {P Q : Matrix μ (Σ j, ι j) (X.subgroupRing H)}

theorem incidenceMatrix_derivation [DecidableEq I] [∀ j, DecidableEq (ι j)] [DecidableEq μ]
    [Fintype I] [∀ j, Fintype (ι j)] [Fintype μ]
    (hp : ∀ a j b, X.IsIncidenceEntry H (x a) ((X.degree ⊤ (s j b) : G) • v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, X.IsIncidenceEntry H (x a) ((X.degree ⊤ (s j b) : G) • w j) (Q a ⟨j, b⟩))
    {S : Type*} [Ring S] (f : X.treeRing T i →+* S) (δ : X.treeRing T i →+ S) (p : T.V → S)
    (hd : ∀ (u : X.homogeneousUnits ⊤) (y : T.V),
      let a := X.treeRingOf T i (X.homogeneousValue u)
      δ a = p ((X.degree ⊤ u : G) • y) * f a - f a * p y)
    (j : I) (z : S) (hz : p (v j) - p (w j) = z)
    (he : ∀ k, k ≠ j → p (v k) = p (w k)) :
    let A := X.incidenceMatrix T i s P + X.incidenceMatrix T i s Q
    A.map δ = (X.incidenceMatrix T i s Q).map f *
      diagonal (fun b : Σ k, ι k => if b.1 = j then z else 0) +
      diagonal (fun a => p (x a)) * A.map f -
      A.map f * diagonal (fun b : Σ k, ι k => p (v b.1)) := by
  intro A
  ext a ⟨k, b⟩
  rw [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply]
  unfold A incidenceMatrix
  simp only [Matrix.add_apply, Matrix.of_apply, map_add]
  have h₁ := (hp a k b).derivation f δ p hd (s k b)
  have h₂ := (hq a k b).derivation f δ p hd (s k b)
  dsimp only at h₁ h₂
  rw [h₁, h₂]
  by_cases h : k = j
  · subst k
    rw [ite_eq_left rfl, ← hz, mul_sub, mul_add, add_mul]
    abel
  · rw [ite_eq_right h, mul_zero, zero_add, he k h, mul_add, add_mul]
    abel

theorem incidenceMatrix_map (U : DivRep (X.treeRing T i))
    (s : ∀ j, ι j → X.homogeneousUnits ⊤) (P : Matrix μ (Σ j, ι j) (X.subgroupRing H)) :
    let D := X.treeRep T i U
    (X.incidenceMatrix T i s P).map U.map = Matrix.of fun a b =>
      X.subgroupMap D H (P a b) * (X.unitHom D (s b.1 b.2) : D.D) := by
  ext a b
  rw [Matrix.map_apply, incidenceMatrix, Matrix.of_apply, map_mul, map_mul]
  rfl

end B0192.CrossedProduct
