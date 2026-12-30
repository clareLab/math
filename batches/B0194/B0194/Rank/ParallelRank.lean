module

public import B0194.Rank.ParallelArrows
public import B0194.Rank.CornerInverse
public import B0194.Rank.RankCongruence

@[expose] public noncomputable section

namespace B0194.triangularSubring

open Matrix

universe u

variable {S T : Type u} [Ring S] [Ring T] (f : S →+* T) (I : Type)
  (p : SylvesterRank S) (q : SylvesterRank T)

theorem normalization : (system f I p q).normalization = 2 := by
  change (Fintype.card Unit : ℝ) + Fintype.card Unit = 2
  simp [Fintype.card_unique, one_add_one_eq_two]

def rank := (system f I p q).rank (by rw [normalization]; norm_num)

theorem rank_eq {m n : ℕ} (A : Mat (triangularSubring f I) m n) :
    (rank f I p q).rank A = (system f I p q).value A / 2 := by
  unfold rank TriangularSystem.rank
  simp only [normalization]

theorem rank_diagonal {m n : ℕ} (A : Mat (triangularSubring f I) m n)
    (hz : ∀ i, A.map (entry f I i) = 0) :
    (rank f I p q).rank A =
      (p.rank (A.map (first f I)) + q.rank (A.map (second f I))) / 2 := by
  rw [rank_eq, TriangularSystem.value_of_diagonal _ _ hz]
  unfold TriangularSystem.diagonalValue
  change ((∑ _ : Unit, p.rankOf (A.map (first f I))) +
    ∑ _ : Unit, q.rankOf (A.map (second f I))) / 2 = _
  simp [SylvesterRank.rankOf_fin]

theorem rank_vertex {m n : ℕ} (A : Mat T m n) :
    (rank f I p q).rank (A.map (vertex f I)) = q.rank A / 2 := by
  rw [rank_diagonal]
  · have h : (A.map (vertex f I)).map (first f I) = 0 := rfl
    rw [h, p.rank_zero, zero_add]
    rfl
  · intro i
    rfl

theorem rank_edge {m n : ℕ} (A : Mat S m n) :
    (rank f I p q).rank (A.map (edge f I)) = p.rank A / 2 := by
  rw [rank_diagonal]
  · have h : (A.map (edge f I)).map (second f I) = 0 := rfl
    rw [h, q.rank_zero, add_zero]
    rfl
  · intro i
    rfl

theorem scalarRank_vertex :
    (rank f I p q).scalarRank (vertex f I 1) = 1 / 2 :=
  (rank_vertex f I p q (Matrix.of fun (_ _ : Fin 1) => 1)).trans
    (congrArg (· / 2) q.scalarRank_one)

theorem scalarRank_edge :
    (rank f I p q).scalarRank (edge f I 1) = 1 / 2 :=
  (rank_edge f I p q (Matrix.of fun (_ _ : Fin 1) => 1)).trans
    (congrArg (· / 2) p.scalarRank_one)

variable (hc : ∀ m n (A : Mat S m n), q.rank (A.map f) = p.rank A)

include hc in
theorem scalarRank_arrow (i : I) :
    (rank f I p q).scalarRank (arrow f I i) = 1 / 2 := by
  classical
  let A := Matrix.of fun (_ _ : Fin 1) => arrow f I i
  have ha (j : I) (hj : j ≠ i) : A.map (entry f I j) = 0 := by
    ext a b
    simp [A, hj]
  have hi : A.map (entry f I i) = Matrix.of fun (_ _ : Fin 1) => (1 : T) := by
    ext a b
    simp [A]
  unfold SylvesterRank.scalarRank
  rw [rank_eq, (system f I p q).value_arrow A i hc (fun _ => rfl) (fun _ => rfl)
    ha]
  change q.rankOf (A.map (entry f I i)) / 2 = _
  rw [hi, q.rankOf_fin]
  exact congrArg (· / 2) q.scalarRank_one

def realization := PP.scalar (rank f I p q)

include hc in
theorem arrow_inverse (i : I) :
    ∃ b : PP.End (rank f I p q),
      realization f I p q (arrow f I i) * b = realization f I p q (vertex f I 1) ∧
      b * realization f I p q (arrow f I i) = realization f I p q (edge f I 1) := by
  let c (x : triangularSubring f I) := Matrix.of fun (_ _ : Fin 1) => x
  let r := rank f I p q
  have hr (x : triangularSubring f I) : r.rankOf (c x) = r.scalarRank x := r.rankOf_fin _
  obtain ⟨B, hl, hu⟩ := PP.exists_cornerInverse r (c (arrow f I i)) (c (vertex f I 1))
    (c (edge f I 1))
    (by apply Matrix.ext; intros; simp [c, Matrix.mul_apply, vertex_arrow])
    (by apply Matrix.ext; intros; simp [c, Matrix.mul_apply, arrow_edge])
    (by rw [hr, hr, scalarRank_vertex, scalarRank_arrow f I p q hc])
    (by rw [hr, hr, scalarRank_edge, scalarRank_arrow f I p q hc])
  refine ⟨B 0 0, ?_, ?_⟩
  · simpa [c, Matrix.mul_apply, realization, r] using congrFun (congrFun hl 0) 0
  · simpa [c, Matrix.mul_apply, realization, r] using congrFun (congrFun hu 0) 0

end B0194.triangularSubring
