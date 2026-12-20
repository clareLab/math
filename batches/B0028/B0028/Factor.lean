module

public import B0028.Growth
public import B0028.Grouped

@[expose] public section

namespace B0028
open Matrix Finset
noncomputable section

variable {K I J L M N : Type*} [Field K] [Fintype I] [Fintype J] [Fintype L]

theorem factor_through (C : Matrix J J K) (A : Matrix M L K) (B : Matrix L N K)
    (room : Fintype.card L ≤ C.rank) :
    ∃ (X : Matrix M J K) (Y : Matrix J N K), A * B = X * C * Y := by
  classical
  obtain ⟨_, U, V, _, one⟩ := support C
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (room.trans_eq (Fintype.card_fin C.rank).symm)
  let P := U.submatrix e id
  let Q := V.submatrix id e
  have unit : P * C * Q = 1 := by
    ext a b
    change (U * C * V) (e a) (e b) = _
    rw [one]
    simp [Matrix.one_apply, e.injective.eq_iff]
  refine ⟨A * P, Q * B, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_assoc A P, Matrix.mul_assoc A, unit, Matrix.mul_one]

def Acts (S T : Quad I K) (F : Matrix (I × I) (I × I) K) :=
  ∀ a b c d, T a b c d = ∑ x, ∑ y, F (a, x) (b, y) * S x y c d

theorem project (S : Quad I K) {P : Matrix I L K} {U : Matrix L I K}
    (h : P * (U * flat S) = flat S) (a b c d : I) :
    S a b c d = ∑ l, P a l * ∑ x, U l x * S x b c d :=
  congrArg (fun M => M a (b, c, d)) h.symm

abbrev RankPair (S T : Quad I K) := Fin (flat T).rank × Fin (flat S).rank

private theorem rearrange {A B : Type*} [Fintype A] [Fintype B]
    (f : A → I → I → I → B → I → K) :
    (∑ i, ∑ z, ∑ p, ∑ y, ∑ j, ∑ x, f i z p y j x) =
      ∑ x, ∑ y, ∑ i, ∑ j, ∑ z, ∑ p, f i z p y j x := by
  let e : (A × I × I × I × B × I) ≃ (I × I × A × B × I × I) :=
    ⟨fun (i, z, p, y, j, x) => (x, y, i, j, z, p), fun (x, y, i, j, z, p) => (i, z, p, y, j, x),
      fun _ => rfl, fun _ => rfl⟩
  have h := Fintype.sum_equiv e (fun (i, z, p, y, j, x) => f i z p y j x)
    (fun (x, y, i, j, z, p) => f i z p y j x) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h

theorem split {S T : Quad I K} (go : Paired S T) :
    ∃ (A : Matrix (I × I) (RankPair S T) K) (B : Matrix (RankPair S T) (I × I) K),
      Acts S T (A * B) := by
  obtain ⟨H, eq⟩ := go
  obtain ⟨P, U, _, left, _⟩ := support (flat S)
  obtain ⟨Q, V, _, right, _⟩ := support (flat T)
  let A : Matrix (I × I) (RankPair S T) K := Matrix.of fun ax l => Q ax.1 l.1 * U l.2 ax.2
  let B : Matrix (RankPair S T) (I × I) K := Matrix.of fun l bx =>
    ∑ z, ∑ p, V l.1 z * H z bx.1 p bx.2 * P p l.2
  refine ⟨A, B, fun a b c d => ?_⟩
  rw [project T right]
  conv_lhs =>
    simp only [eq, mul_sum]
    arg 2; ext i
    arg 2; ext z
    arg 2; ext p
    arg 2; ext y
    rw [project S left]
  simp only [A, B, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, mul_sum, sum_mul]
  rw [rearrange]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ac_rfl

end
end B0028
