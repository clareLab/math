module

public import B0028.Factor

@[expose] public section

namespace B0028
open Matrix Finset
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

def Restricts4 (S : Tensor4 I K) (T : Tensor4 J K) :=
  ∃ A B C D : J → I → K, ∀ a b c d,
    T a b c d = ∑ x, ∑ y, ∑ z, ∑ w, A a x * B b y * C c z * D d w * S x y z w

def kron4 (S : Tensor4 I K) (W : Tensor4 J K) : Tensor4 (I × J) K :=
  fun x y z w => S x.1 y.1 z.1 w.1 * W x.2 y.2 z.2 w.2

private theorem contract (S : Tensor4 I K) (W : Tensor4 J K)
    (C D : I → I → K) (u v : J → K) (x y c d : I) (i j : J) (a b : K) :
    (∑ z : I × J, ∑ w : I × J,
      a*b * (C c z.1 * u z.2) * (D d w.1 * v w.2) * kron4 S W (x, i) (y, j) z w) =
    a * sliceMatrix W u v i j * b * mapLast2 S C D x y c d := by
  rw [sliceMatrix_apply]
  simp only [Fintype.sum_prod_type, kron4, mapLast2, sum_mul, mul_sum]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ac_rfl

theorem kron4_restricts {S T : Tensor4 I K} (hG : Grouped S T) (W : Tensor4 J K) (u v : J → K)
    (hrank : (flattening T).rank * (flattening S).rank ≤ (sliceMatrix W u v).rank) :
    Restricts4 (kron4 S W) T := by
  obtain ⟨C, D, hP⟩ := hG
  obtain ⟨A, B, eq⟩ := exists_factor_of_paired hP
  have hle := (Nat.mul_le_mul_left (flattening T).rank (rank_flattening_mapLast2 S C D)).trans hrank
  obtain ⟨X, Y, hXY⟩ := factor_through (sliceMatrix W u v) A B
    (by simpa only [RankPair, Fintype.card_prod, Fintype.card_fin] using hle)
  rw [hXY] at eq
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
