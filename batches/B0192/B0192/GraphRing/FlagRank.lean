module

public import B0192.GraphRing.TransportRank
public import B0192.Hughes.IncidenceTwist

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {D B : DivRep (X.sub ⊤)}

variable {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ j, Fintype (ι j)] {μ : Type*} [Fintype μ] {x : μ → T.V} {v w : I → T.V}
  {E : I → Subgroup (⊤ : Subgroup G)}
  {P Q : Matrix μ (Σ j, ι j) X.R}
  {n : I → ℕ} (W : ∀ j, Matrix (ι j) (Fin (n j)) (X.subgroupRing (E j)))

omit [Fintype μ] in
theorem exists_flag_matrix
    (hp : ∀ a j b, IsTransportEntry T X (x a) (v j) (P a ⟨j, b⟩))
    (he : ∀ j, E j ≤ stabilizer (⊤ : Subgroup G) (v j)) :
    ∃ M : Matrix μ (Σ j, Fin (n j)) X.R,
      (∀ a b, IsTransportEntry T X (x a) (v b.1) (M a b)) ∧
      ∀ C : DivRep (X.sub ⊤), M.map (X.totalMap C) =
        P.map (X.totalMap C) * blockDiagonal' (fun j => (W j).map (X.subgroupMap C (E j))) := by
  let M := Matrix.of fun a (b : Σ j, Fin (n j)) =>
    ∑ k, P a ⟨b.1, k⟩ * (W b.1 k b.2).val
  refine ⟨M, ?_, ?_⟩
  · intro a b
    have hh : (E b.1).map (⊤ : Subgroup G).subtype ≤ stabilizer G (v b.1) := by
      rintro _ ⟨g, hg, rfl⟩
      exact he _ hg
    exact IsTransportEntry.sum _ _ fun k _ =>
      (hp _ _ _).mul (IsTransportEntry.of_sub hh (W b.1 k b.2))
  intro C
  ext a ⟨j, b⟩
  rw [mul_blockDiagonal'_apply, Matrix.map_apply]
  unfold M
  rw [Matrix.of_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_mul _ _ _

theorem columnRank_le_of_flags (hd : X.IsHughesFree ⊤ D) (B : DivRep (X.sub ⊤))
    (hv : ∀ v : T.V, IsLewin (stabilizer G v))
    (hp : ∀ a j b, IsTransportEntry T X (x a) (v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, IsTransportEntry T X (x a) (w j) (Q a ⟨j, b⟩))
    (he : ∀ j, E j ≤ stabilizer (⊤ : Subgroup G) (v j))
    (he' : ∀ j, E j ≤ stabilizer (⊤ : Subgroup G) (w j)) :
    let M (C : DivRep (X.sub ⊤)) :=
      blockDiagonal' (fun j => (W j).map (X.subgroupMap C (E j)))
    columnRank (fromCols (P.map (X.totalMap B) * M B) (Q.map (X.totalMap B) * M B)) ≤
      columnRank (fromCols (P.map (X.totalMap D) * M D) (Q.map (X.totalMap D) * M D)) := by
  intro M
  obtain ⟨Y, hy, hy'⟩ := exists_flag_matrix W hp he
  obtain ⟨Z, hz, hz'⟩ := exists_flag_matrix W hq he'
  have hh (C : DivRep (X.sub ⊤)) : (fromCols Y Z).map (X.totalMap C) =
      fromCols (P.map (X.totalMap C) * M C) (Q.map (X.totalMap C) * M C) := by
    unfold M
    rw [← hy', ← hz']
    ext a (b | b) <;> rfl
  rw [← hh B, ← hh D]
  apply columnRank_le_of_transport hd B hv (x := x)
    (y := Sum.elim (fun b => v b.1) (fun b => w b.1))
  rintro a (b | b)
  · exact hy a b
  · exact hz a b

end B0192.CrossedProduct
