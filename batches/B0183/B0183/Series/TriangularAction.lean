module

public import B0183.Series.TensorAction
public import Mathlib.LinearAlgebra.TensorProduct.Associator

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series.FiniteAction

open LinearMap Module
open scoped TensorProduct

universe u w

variable {k : Type u} [Field k] {X : Type w} (P Q : FiniteAction k X)
  (R : FiniteAction k X)
  (T : P.V →ₗ[k] Q.V →ₗ[k] R.V)
  (hT : ∀ x v z, R.generator x (T v z) =
    T (P.generator x v) z + T v (Q.generator x z))
  (π : (Q.V →ₗ[k] k) → R.V →ₗ[k] P.V)
  (hπ : ∀ φ v z, π φ (T v z) = φ z • v)
  (b : Basis (Fin Q.dim) k Q.V)
  (hb : ∀ x (j i : Fin Q.dim), i ≤ j → b.coord i (Q.generator x (b j)) = 0)

include hT hπ hb in
theorem triangular_word (w : List X) (i j : Fin Q.dim) (hij : i ≤ j) (v : P.V) :
    π (b.coord i) ((w.map R.generator).prod (T v (b j))) =
      if i = j then (w.map P.generator).prod v else 0 := by
  induction w using List.reverseRecOn generalizing j v with
  | nil =>
    simp [hπ, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, eq_comm]
  | append_singleton w x ih =>
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      mul_apply_eq_comp, hT, map_add, ih j hij]
    have he : π (b.coord i) ((w.map R.generator).prod (T v (Q.generator x (b j)))) = 0 := by
      rw [← b.sum_repr (Q.generator x (b j)), map_sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [map_smul, map_smul, map_smul]
      rcases le_or_gt t j with h | h
      · rw [show b.repr (Q.generator x (b j)) t = 0 from hb x j t h, zero_smul]
      · rw [ih t (hij.trans h.le), ite_eq_right (ne_of_lt (hij.trans_lt h)), smul_zero]
    rw [he, add_zero]

variable [Fintype X]

include hT hπ hb in
theorem triangular_series (f : Series k X) (i j : Fin Q.dim) (hij : i ≤ j) (v : P.V) :
    π (b.coord i) (R.action f (T v (b j))) = if i = j then P.action f v else 0 := by
  rw [R.expansion (R.length + P.length) (Nat.le_add_right _ _),
    P.expansion (R.length + P.length) (Nat.le_add_left _ _)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    triangular_word P Q R T hT π hπ b hb _ i j hij]
  split <;> simp

include hT hπ hb in
theorem triangular_rank {a c : ℕ} (A : Mat (Series k X) a c) :
    Q.dim * P.rank A ≤ R.rank A := by
  let L : (Fin Q.dim → Fin c → P.V) →ₗ[k] (Fin c → R.V) :=
    LinearMap.pi fun r => ∑ j, (T.flip (b j)) ∘ₗ LinearMap.proj r ∘ₗ LinearMap.proj j
  let S := operatorMatrixMap (A.map R.action)
  let p : Fin Q.dim → (Fin a → R.V) →ₗ[k] (Fin a → P.V) :=
    fun i => LinearMap.pi fun r => π (b.coord i) ∘ₗ LinearMap.proj r
  have he (i : Fin Q.dim) (x : Fin Q.dim → Fin c → P.V) (hx : ∀ j < i, x j = 0) :
      p i ((S ∘ₗ L) x) = operatorMatrixMap (A.map P.action) (x i) := by
    funext r
    change π (b.coord i) (operatorMatrixMap (A.map R.action) (L x) r) = _
    rw [operatorMatrixMap_apply, operatorMatrixMap_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hl : L x s = ∑ j, T (x j s) (b j) := by simp [L]
    rw [hl, map_sum, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Matrix.map_apply, triangular_series P Q R T hT π hπ b hb _ i i le_rfl, ite_eq_left rfl]
      rfl
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · simp [hx j h]
      · rw [Matrix.map_apply, triangular_series P Q R T hT π hπ b hb _ i j h.le,
          ite_eq_right h.ne]
  refine le_trans (mul_finrank_range_le_of_triangular Q.dim (S ∘ₗ L) p
    (operatorMatrixMap (A.map P.action)) ?_ ?_) (Submodule.finrank_mono (range_comp_le_range _ _))
  · intro i x hx
    rw [he i x (fun j hj => hx j hj.le), hx i le_rfl, map_zero]
  · intro i v
    rw [he i _ (fun j hj => Pi.single_eq_of_ne hj.ne _), Pi.single_eq_same]

end B0183.Series.FiniteAction
