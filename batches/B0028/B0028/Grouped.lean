module

public import B0028.Flatten

@[expose] public section

namespace B0028
open Finset Matrix B0021.Statements
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

def mapLast2 (S : Tensor4 I K) (C D : I → I → K) : Tensor4 I K :=
  fun i j c d => ∑ k, ∑ l, C c k * D d l * S i j k l

def Paired (S T : Tensor4 I K) :=
  ∃ H : Tensor4 I K, ∀ a b c d, T a b c d = ∑ x, ∑ y, H a b x y * S x y c d

def Grouped (S T : Tensor4 I K) := ∃ C D : I → I → K, Paired (mapLast2 S C D) T

def AfterMerging (S T : Tensor I K) :=
  ∀ p : ModePerm, Grouped (curryPerm S p) (curryPerm T p)

theorem linear_of_grouped {S T : Tensor I K}
    (h : ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) :
    AfterMerging S T := by
  classical
  intro p
  obtain ⟨f, g, a, b, hT⟩ := grouped_at_pair h p
  let C := fun c k => if k = a c then (1 : K) else 0
  let D := fun d l => if l = b d then (1 : K) else 0
  refine ⟨C, D, fun i j x y => if x = f i j ∧ y = g i j then 1 else 0, fun i j c d => ?_⟩
  have eq (x y) : mapLast2 (curryPerm S p) C D x y c d = curryPerm S p x y (a c) (b d) := by
    rw [mapLast2, Fintype.sum_eq_single (a c)]
    · simp [C, D]
    intro k ne
    simp [C, ne]
  rw [hT, Fintype.sum_eq_single (f i j)]
  · simp [eq]
  intro x ne
  simp [ne]

theorem Paired.pow {S T : Tensor4 I K} (h : Paired S T) (n : ℕ) :
    Paired (tpow S n) (tpow T n) := by
  obtain ⟨F, hT⟩ := h
  refine ⟨tpow F n, fun a b c d => ?_⟩
  simp only [tpow, hT, Fintype.prod_sum, prod_mul_distrib]

theorem Grouped.pow {S T : Tensor4 I K} (h : Grouped S T) (n : ℕ) :
    Grouped (tpow S n) (tpow T n) := by
  obtain ⟨C, D, hT⟩ := h
  refine ⟨kroneckerPow (Matrix.of C) n, kroneckerPow (Matrix.of D) n, ?_⟩
  have eq : mapLast2 (tpow S n) (kroneckerPow (Matrix.of C) n) (kroneckerPow (Matrix.of D) n) =
      tpow (mapLast2 S C D) n := by
    funext a b c d
    simp only [kroneckerPow, of_apply, tpow, mapLast2, Fintype.prod_sum, prod_mul_distrib]
  rw [eq]
  exact hT.pow n

theorem rank_flattening_mapLast2 (S : Tensor4 I K) (C D : I → I → K) :
    (flattening (mapLast2 S C D)).rank ≤ (flattening S).rank := by
  classical
  let M : Matrix (I × I × I) (I × I × I) K := Matrix.of fun x y =>
    if x.1 = y.1 then C y.2.1 x.2.1 * D y.2.2 x.2.2 else 0
  have eq : flattening (mapLast2 S C D) = flattening S * M := by
    ext a y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single y.1]
    · simp only [flattening, of_apply, M, ite_true, mapLast2, Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    intro x ne
    simp [M, ne]
  rw [eq]
  exact rank_mul_le_left ..

theorem AfterMerging.local_rank {S T : Tensor I K} (hST : AfterMerging S T) (p : ModePerm) :
    (flattening (curryPerm T p)).rank ≤ (flattening (curryPerm S p)).rank := by
  obtain ⟨C, D, H, eq⟩ := hST (p.trans swapHalves)
  let M : Matrix (I × I × I) (I × I × I) K := Matrix.of fun x y =>
    D y.1 x.1 * H y.2.1 y.2.2 x.2.1 x.2.2
  have e : flattening (curryPerm T p) = (Matrix.of C * flattening (curryPerm S p)) * M := by
    ext a t
    have entry := eq t.2.1 t.2.2 a t.1
    simp only [mapLast2, curryPerm_swapHalves] at entry
    simp only [flattening, of_apply, entry, Matrix.mul_apply, M, Fintype.sum_prod_type_right,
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
