module

public import B0192.Criteria.Incidence.Minimizer
public import B0192.Criteria.Incidence.VertexEntry

public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix VertexDiagram

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (U : DivRep (X.treeRing T i))

theorem exists_vertexEntry_of_coefficient {M : Subgroup G} {x : T.V}
    (hm : M ≤ stabilizer G x) (a : X.coefficientField (X.treeRep T i U) M) :
    ∃ b, IsVertexEntry T X i x x b ∧ U.map b = a.val := by
  revert a
  rw [← X.unitClosure_eq_coefficientField (X.treeRep T i U) (show M ≤ ⊤ from le_top)]
  intro a
  induction a using unitClosure_induction with
  | gen u hu =>
    exact ⟨_, IsVertexEntry.unit u (show X.totalDegree u • x = x from hm hu), rfl⟩
  | one =>
    refine ⟨1, Or.inr ⟨rfl, 1, ?_⟩, map_one U.map⟩
    rw [mul_one, Units.mul_inv, map_one]
  | add _ _ h h' =>
    obtain ⟨b, hb, he⟩ := h
    obtain ⟨c, hc, he'⟩ := h'
    exact ⟨b + c, hb.add hc, by rw [map_add, he, he']; rfl⟩
  | mul _ _ h h' =>
    obtain ⟨b, hb, he⟩ := h
    obtain ⟨c, hc, he'⟩ := h'
    exact ⟨b * c, hb.mul hc, by rw [map_mul, he, he']; rfl⟩
  | neg _ h =>
    obtain ⟨b, hb, he⟩ := h
    exact ⟨-b, hb.neg, by rw [map_neg, he]; rfl⟩
  | inv a h =>
    obtain ⟨b, hb, he⟩ := h
    change ∃ c, IsVertexEntry T X i x x c ∧ U.map c = a.val⁻¹
    rw [← he]
    by_cases hz : b = 0
    · exact ⟨0, .zero, by rw [hz, map_zero]; exact (inv_zero (G₀ := U.D)).symm⟩
    obtain ⟨c, hc, hcb, -⟩ := hb.inverse hz
    exact ⟨c, hc, eq_inv_of_mul_eq_one_left (by rw [← map_mul, hcb, map_one])⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ j, Fintype (ι j)] {μ : Type*}
  {r : μ → T.V} {v w : I → T.V} {P Q : Matrix μ (Σ j, ι j) (X.treeRing T i)}
  {n : I → ℕ} {M : I → Subgroup G}

theorem exists_vertexEntry_matrix_of_flag
    (hp : ∀ a j b, IsVertexEntry T X i (r a) (v j) (P a ⟨j, b⟩))
    (hm : ∀ j, M j ≤ stabilizer G (v j))
    (W : ∀ j, Matrix (ι j) (Fin (n j)) (X.coefficientField (X.treeRep T i U) (M j))) :
    ∃ B : Matrix μ (Σ j, Fin (n j)) (X.treeRing T i),
      (∀ a b, IsVertexEntry T X i (r a) (v b.1) (B a b)) ∧
      B.map U.map = P.map U.map *
        incidenceBlock (D := U.D)
          (fun j => (X.coefficientField (X.treeRep T i U) (M j)).subtype) W := by
  choose L hl he using fun j k b => exists_vertexEntry_of_coefficient U (hm j) (W j k b)
  let B := Matrix.of fun a (b : Σ j, Fin (n j)) => ∑ k, P a ⟨b.1, k⟩ * L b.1 k b.2
  refine ⟨B, fun a b => IsVertexEntry.sum _ _ fun k _ => (hp a b.1 k).mul (hl b.1 k b.2), ?_⟩
  ext a ⟨j, b⟩
  unfold incidenceBlock B
  rw [mul_blockDiagonal'_apply, Matrix.map_apply, Matrix.of_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, he]; rfl

theorem exists_vertexEntry_matrix_of_incidence
    (hp : ∀ a j b, IsVertexEntry T X i (r a) (v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, IsVertexEntry T X i (r a) (w j) (Q a ⟨j, b⟩))
    (hm : ∀ j, M j ≤ stabilizer G (v j) ⊓ stabilizer G (w j))
    (W : ∀ j, Matrix (ι j) (Fin (n j)) (X.coefficientField (X.treeRep T i U) (M j))) :
    let Y := incidenceBlock (D := U.D)
          (fun j => (X.coefficientField (X.treeRep T i U) (M j)).subtype) W
    let C := Σ j, Fin (n j)
    let t : C ⊕ C → T.V := Sum.elim (fun b => v b.1) (fun b => w b.1)
    ∃ B : Matrix μ (C ⊕ C) (X.treeRing T i),
      (∀ a b, IsVertexEntry T X i (r a) (t b) (B a b)) ∧
      B.map U.map = fromCols (P.map U.map * Y) (Q.map U.map * Y) := by
  intro Y C t
  obtain ⟨A, ha, he⟩ := exists_vertexEntry_matrix_of_flag U hp
    (fun j => (hm j).trans inf_le_left) W
  obtain ⟨B, hb, hf⟩ := exists_vertexEntry_matrix_of_flag U hq
    (fun j => (hm j).trans inf_le_right) W
  refine ⟨fromCols A B, ?_, ?_⟩
  · rintro a (b | b)
    · exact ha a b
    · exact hb a b
  · unfold Y
    rw [← he, ← hf]
    ext a (b | b) <;> rfl

end B0192.CrossedProduct
