module

public import B0194.Rank.ParallelRank
public import B0194.Rank.CornerHom

@[expose] public noncomputable section

namespace B0194.triangularSubring

open Matrix

universe u

variable {S T : Type u} [Ring S] [Ring T] (f : S →+* T) (I : Type)
  (p : SylvesterRank S) (q : SylvesterRank T)

theorem vertex_mul (x y : T) : vertex f I (x * y) = vertex f I x * vertex f I y := by
  apply ext <;> simp [entry_mul]

theorem edge_mul (x y : S) : edge f I (x * y) = edge f I x * edge f I y := by
  apply ext <;> simp [entry_mul]

def vertexHom : T →ₙ+* PP.End (rank f I p q) where
  toFun x := realization f I p q (vertex f I x)
  map_zero' := by
    rw [show vertex f I 0 = 0 by apply ext <;> simp, map_zero]
  map_add' x y := by
    rw [show vertex f I (x + y) = vertex f I x + vertex f I y by apply ext <;> simp, map_add]
  map_mul' x y := by rw [vertex_mul, map_mul]

def edgeId := realization f I p q (edge f I 1)

theorem idempotent : edgeId f I p q * edgeId f I p q = edgeId f I p q := by
  rw [edgeId, ← map_mul, ← edge_mul, one_mul]

theorem edgeId_rank : (PP.endRank (rank f I p q)).scalarRank (edgeId f I p q) = 1 / 2 :=
  (PP.endRank_map (rank f I p q) (of fun (_ _ : Fin 1) => edge f I 1)).trans
    (scalarRank_edge f I p q)

theorem edgeId_pos : 0 < (PP.endRank (rank f I p q)).scalarRank (edgeId f I p q) := by
  rw [edgeId_rank]
  norm_num

def cornerRank := Corner.rank (idempotent f I p q) (PP.endRank (rank f I p q))
  (edgeId_pos f I p q)

variable (hc : ∀ m n (A : Mat S m n), q.rank (A.map f) = p.rank A)

def backward (hc : ∀ m n (A : Mat S m n), q.rank (A.map f) = p.rank A) (i : I) :=
  (arrow_inverse f I p q hc i).choose

def forward (i : I) := realization f I p q (arrow f I i)

theorem forward_backward (i : I) :
    forward f I p q i * backward f I p q hc i = vertexHom f I p q 1 :=
  (arrow_inverse f I p q hc i).choose_spec.1

theorem backward_forward (i : I) :
    backward f I p q hc i * forward f I p q i = edgeId f I p q :=
  (arrow_inverse f I p q hc i).choose_spec.2

def copyHom (hc : ∀ m n (A : Mat S m n), q.rank (A.map f) = p.rank A) (i : I) :
    T →+* Corner (idempotent f I p q) :=
  Corner.hom (idempotent f I p q) (vertexHom f I p q)
    (forward_backward f I p q hc i) (backward_forward f I p q hc i)

theorem copyHom_apply (i : I) (x : T) :
    Corner.val (idempotent f I p q) (copyHom f I p q hc i x) =
      backward f I p q hc i * vertexHom f I p q x * forward f I p q i := rfl

theorem copyHom_edge (i : I) (s : S) :
    Corner.val (idempotent f I p q) (copyHom f I p q hc i (f s)) =
      realization f I p q (edge f I s) := by
  have he : vertexHom f I p q (f s) * forward f I p q i =
      forward f I p q i * realization f I p q (edge f I s) := by
    change realization f I p q (vertex f I (f s)) * realization f I p q (arrow f I i) = _
    rw [← map_mul, intertwine, map_mul]
    rfl
  rw [copyHom_apply, mul_assoc, he, ← mul_assoc, backward_forward, edgeId, ← map_mul,
    ← edge_mul, one_mul]

theorem agree (i j : I) : (copyHom f I p q hc i).comp f = (copyHom f I p q hc j).comp f := by
  exact RingHom.ext fun s => Corner.injective (idempotent f I p q)
    ((copyHom_edge f I p q hc i s).trans (copyHom_edge f I p q hc j s).symm)

theorem rank_copyHom (i : I) {m n : ℕ} (X : Mat T m n) :
    (cornerRank f I p q).rank (X.map (copyHom f I p q hc i)) = q.rank X := by
  have hv : (PP.endRank (rank f I p q)).rank (X.map (vertexHom f I p q)) = q.rank X / 2 :=
    (PP.endRank_map _ (X.map (vertex f I))).trans (rank_vertex f I p q X)
  rw [cornerRank, copyHom, Corner.rank_hom, hv, edgeId_rank]
  ring

end B0194.triangularSubring
