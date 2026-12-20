module

public import B0028.Factor

@[expose] public section

namespace B0028
open Matrix Finset
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

def QuadRestricts (S : Quad I K) (T : Quad J K) :=
  ∃ A B C D : J → I → K, ∀ a b c d,
    T a b c d = ∑ x, ∑ y, ∑ z, ∑ w, A a x * B b y * C c z * D d w * S x y z w

def joint (S : Quad I K) (W : Quad J K) : Quad (I × J) K :=
  fun x y z w => S x.1 y.1 z.1 w.1 * W x.2 y.2 z.2 w.2

private theorem contract (S : Quad I K) (W : Quad J K)
    (C D : I → I → K) (u v : J → K) (x y c d : I) (i j : J) (a b : K) :
    (∑ z : I × J, ∑ w : I × J,
      a*b * (C c z.1 * u z.2) * (D d w.1 * v w.2) * joint S W (x, i) (y, j) z w) =
    a * cut W u v i j * b * side S C D x y c d := by
  rw [cut_apply]
  simp only [Fintype.sum_prod_type, joint, side, sum_mul, mul_sum]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ac_rfl

theorem joint_restricts {S T : Quad I K} (go : Grouped S T) (W : Quad J K) (u v : J → K)
    (room : (flat T).rank * (flat S).rank ≤ (cut W u v).rank) :
    QuadRestricts (joint S W) T := by
  obtain ⟨C, D, action⟩ := go
  obtain ⟨A, B, eq⟩ := split action
  have fit := (Nat.mul_le_mul_left (flat T).rank (side_rank S C D)).trans room
  obtain ⟨X, Y, factored⟩ := factor_through (cut W u v) A B
    (by simpa only [RankPair, Fintype.card_prod, Fintype.card_fin] using fit)
  rw [factored] at eq
  refine ⟨fun a x => X (a, x.1) x.2, fun b y => Y y.2 (b, y.1),
    fun c z => C c z.1 * u z.2, fun d w => D d w.1 * v w.2, fun a b c d => ?_⟩
  rw [eq]
  conv_rhs =>
    rw [Fintype.sum_prod_type]
    arg 2; ext x
    arg 2; ext i
    rw [Fintype.sum_prod_type]
  simp only [contract, Matrix.mul_apply, sum_mul]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_comm

end
end B0028
