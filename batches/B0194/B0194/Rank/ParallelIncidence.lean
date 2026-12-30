module

public import B0194.Rank.ParallelHom

@[expose] public noncomputable section

namespace B0194.triangularSubring

open Matrix

universe u

variable {S T : Type u} [Ring S] [Ring T] (f : S →+* T) (I : Type)
  (p : SylvesterRank S) (q : SylvesterRank T)

variable (hc : ∀ m n (A : Mat S m n), q.rank (A.map f) = p.rank A)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem rankOf_le_diagonal {R : Type*} [Ring R] (r : SylvesterRank R) (A B : Matrix ι κ R)
    (x : ι → R) (y : κ → R) (he : ∀ i j, A i j = x i * B i j * y j) :
    r.rankOf A ≤ r.rankOf B := by
  classical
  have hh : A = diagonal x * B * diagonal y := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, he]
  rw [hh]
  exact (r.rankOf_mul_le_left _ _).trans (r.rankOf_mul_le_right _ _)

theorem cornerRank_eq (A : Matrix ι κ (Corner (idempotent f I p q))) :
    (cornerRank f I p q).rankOf A = (PP.endRank (rank f I p q)).rankOf
      (A.map (Corner.val (idempotent f I p q))) / (1 / 2) := by
  rw [← edgeId_rank f I p q]
  rfl

theorem realization_rank (A : Matrix ι κ (triangularSubring f I)) :
    (PP.endRank (rank f I p q)).rankOf (A.map (realization f I p q)) / (1 / 2) =
      (system f I p q).value A := by
  let e := (Fintype.equivFin ι).symm
  let g := (Fintype.equivFin κ).symm
  have h : (PP.endRank (rank f I p q)).rankOf (A.map (realization f I p q)) =
      (rank f I p q).rank (A.submatrix e g) := PP.endRank_map _ _
  rw [h, rank_eq, TriangularSystem.value_reindex]
  ring

theorem forward_copy (i : I) (x : T) :
    forward f I p q i * Corner.val (idempotent f I p q) (copyHom f I p q hc i x) =
      vertexHom f I p q x * forward f I p q i := by
  rw [copyHom_apply, ← mul_assoc, ← mul_assoc, forward_backward, Corner.left_mul]

variable (r : ι → I) (A : Matrix ι κ T) (B : Matrix ι μ T)

def incidence : Matrix ι (κ ⊕ μ) (triangularSubring f I) :=
  fromCols (Matrix.of fun i j => vertex f I (A i j) * arrow f I (r i)) (B.map (vertex f I))

def copies : Matrix ι (κ ⊕ μ) (Corner (idempotent f I p q)) :=
  Matrix.of fun i j => copyHom f I p q hc (r i) (fromCols A B i j)

theorem rank_copies (c : μ → I) (hb : ∀ i j, r i ≠ c j → B i j = 0) :
    (cornerRank f I p q).rankOf (copies f I p q hc r A B) =
      (system f I p q).value (incidence f I r A B) := by
  rw [cornerRank_eq, ← realization_rank f I p q (incidence f I r A B)]
  congr 1
  apply le_antisymm
  · apply rankOf_le_diagonal _ _ _ (fun i => backward f I p q hc (r i))
      (Sum.elim (fun _ => 1) (fun j => forward f I p q (c j)))
    intro i j
    cases j with
    | inl j =>
      change _ = _ * realization f I p q (vertex f I (A i j) * arrow f I (r i)) * 1
      rw [mul_one, map_mul, ← mul_assoc]
      rfl
    | inr j =>
      change Corner.val _ (copyHom f I p q hc (r i) (B i j)) =
        _ * vertexHom f I p q (B i j) * forward f I p q (c j)
      by_cases h : r i = c j
      · rw [← h, copyHom_apply]
      simp [hb i j h]
  · apply rankOf_le_diagonal _ _ _ (fun i => forward f I p q (r i))
      (Sum.elim (fun _ => 1) (fun j => backward f I p q hc (c j)))
    intro i j
    cases j with
    | inl j =>
      change realization f I p q (vertex f I (A i j) * arrow f I (r i)) =
        _ * Corner.val _ (copyHom f I p q hc (r i) (A i j)) * 1
      rw [map_mul, mul_one, forward_copy]
      rfl
    | inr j =>
      change vertexHom f I p q (B i j) = forward f I p q (r i) *
        Corner.val _ (copyHom f I p q hc (r i) (B i j)) * backward f I p q hc (c j)
      by_cases h : r i = c j
      · rw [← h, forward_copy, mul_assoc, forward_backward, Corner.right_mul]
      simp [hb i j h]

end B0194.triangularSubring
