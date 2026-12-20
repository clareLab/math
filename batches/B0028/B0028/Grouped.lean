module

public import B0028.Flatten

@[expose] public section

namespace B0028
open Finset Matrix B0021.Statements
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

def side (S : Quad I K) (C D : I → I → K) : Quad I K :=
  fun i j c d => ∑ k, ∑ l, C c k * D d l * S i j k l

def Paired (S T : Quad I K) :=
  ∃ H : Quad I K, ∀ a b c d, T a b c d = ∑ x, ∑ y, H a b x y * S x y c d

def Grouped (S T : Quad I K) := ∃ C D : I → I → K, Paired (side S C D) T

def AfterMerging (S T : Tensor I K) :=
  ∀ p : Frame, Grouped (read S p) (read T p)

theorem linear_of_grouped {S T : Tensor I K}
    (h : ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) :
    AfterMerging S T := by
  classical
  intro p
  obtain ⟨f, g, a, b, go⟩ := grouped_at_pair h p
  let C := fun c k => if k = a c then (1 : K) else 0
  let D := fun d l => if l = b d then (1 : K) else 0
  refine ⟨C, D, fun i j x y => if x = f i j ∧ y = g i j then 1 else 0, fun i j c d => ?_⟩
  have eq (x y) : side (read S p) C D x y c d = read S p x y (a c) (b d) := by
    rw [side, Fintype.sum_eq_single (a c)]
    · simp [C, D]
    intro k ne
    simp [C, ne]
  rw [go, Fintype.sum_eq_single (f i j)]
  · simp [eq]
  intro x ne
  simp [ne]

theorem Paired.raised {S T : Quad I K} (h : Paired S T) (n : ℕ) :
    Paired (repeatQ S n) (repeatQ T n) := by
  obtain ⟨F, go⟩ := h
  refine ⟨repeatQ F n, fun a b c d => ?_⟩
  simp only [repeatQ, go, Fintype.prod_sum, prod_mul_distrib]

theorem Grouped.raised {S T : Quad I K} (h : Grouped S T) (n : ℕ) :
    Grouped (repeatQ S n) (repeatQ T n) := by
  obtain ⟨C, D, go⟩ := h
  refine ⟨parallel (Matrix.of C) n, parallel (Matrix.of D) n, ?_⟩
  have eq : side (repeatQ S n) (parallel (Matrix.of C) n) (parallel (Matrix.of D) n) =
      repeatQ (side S C D) n := by
    funext a b c d
    simp only [parallel, of_apply, repeatQ, side, Fintype.prod_sum, prod_mul_distrib]
  rw [eq]
  exact go.raised n

theorem side_rank (S : Quad I K) (C D : I → I → K) :
    (flat (side S C D)).rank ≤ (flat S).rank := by
  classical
  let M : Matrix (I × I × I) (I × I × I) K := Matrix.of fun x y =>
    if x.1 = y.1 then C y.2.1 x.2.1 * D y.2.2 x.2.2 else 0
  have eq : flat (side S C D) = flat S * M := by
    ext a y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single y.1]
    · simp only [flat, of_apply, M, ite_true, side, Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    intro x ne
    simp [M, ne]
  rw [eq]
  exact rank_mul_le_left ..

theorem AfterMerging.local_rank {S T : Tensor I K} (same : AfterMerging S T) (p : Frame) :
    (flat (read T p)).rank ≤ (flat (read S p)).rank := by
  obtain ⟨C, D, H, eq⟩ := same (p.trans complement)
  let M : Matrix (I × I × I) (I × I × I) K := Matrix.of fun x y =>
    D y.1 x.1 * H y.2.1 y.2.2 x.2.1 x.2.2
  have e : flat (read T p) = (Matrix.of C * flat (read S p)) * M := by
    ext a t
    have entry := eq t.2.1 t.2.2 a t.1
    simp only [side, exchange] at entry
    simp only [flat, of_apply, entry, Matrix.mul_apply, M, Fintype.sum_prod_type_right,
      sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  rw [e]
  exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)

end
end B0028
