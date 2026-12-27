module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace B0172

open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def weightedInner {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (x z : ι → F) : ℝ :=
  ∑ k, ∑ j, B k j * ⟪x k, z j⟫

def sqDist (B : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) : ℝ :=
  B a a + B b b - 2 * B a b

def sixteenAreaSq (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  2 * (sqDist B 0 1 * sqDist B 1 2 + sqDist B 1 2 * sqDist B 2 0 + sqDist B 2 0 * sqDist B 0 1) -
    sqDist B 0 1 ^ 2 - sqDist B 1 2 ^ 2 - sqDist B 2 0 ^ 2

noncomputable def edgeWeight (B : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3) : ℝ :=
  2 * (sqDist B b c + sqDist B c a - sqDist B a b) / sixteenAreaSq B

noncomputable def weightedLaplacian (B : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → F) : Fin 3 → F :=
  ![edgeWeight B 0 1 2 • (w 0 - w 1) - edgeWeight B 2 0 1 • (w 2 - w 0),
    edgeWeight B 1 2 0 • (w 1 - w 2) - edgeWeight B 0 1 2 • (w 0 - w 1),
    edgeWeight B 2 0 1 • (w 2 - w 0) - edgeWeight B 1 2 0 • (w 1 - w 2)]

section Form

variable {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ)

theorem weightedInner_comm (hB : ∀ i j, B i j = B j i) (x z : ι → F) :
    weightedInner B z x = weightedInner B x z := by
  unfold weightedInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hB b a, real_inner_comm (x a) (z b)]

theorem weightedInner_sub_smul (t : ℝ) (x z : ι → F) :
    weightedInner B (fun i ↦ t • x i - z i) (fun i ↦ t • x i - z i) =
      t ^ 2 * weightedInner B x x - t * weightedInner B x z - t * weightedInner B z x +
        weightedInner B z z := by
  have h : ∀ k j, B k j * ⟪t • x k - z k, t • x j - z j⟫ =
      t ^ 2 * (B k j * ⟪x k, x j⟫) - t * (B k j * ⟪x k, z j⟫) - t * (B k j * ⟪z k, x j⟫) +
        B k j * ⟪z k, z j⟫ := by
    intro k j
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [weightedInner, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem weightedInner_le_of_nonneg (hB : ∀ i j, B i j = B j i)
    (hpos : ∀ y : ι → F, 0 ≤ weightedInner B y y) (x z : ι → F) {t : ℝ} (ht : 0 < t) :
    weightedInner B x z ≤ (t * weightedInner B x x + weightedInner B z z / t) / 2 := by
  have h := hpos fun i ↦ t • x i - z i
  rw [weightedInner_sub_smul, weightedInner_comm B hB x z] at h
  have key : (t * weightedInner B x x + weightedInner B z z / t) / 2 - weightedInner B x z =
      (t ^ 2 * weightedInner B x x - t * weightedInner B x z - t * weightedInner B x z +
        weightedInner B z z) / (2 * t) := by
    field_simp
    ring
  have h2 := div_nonneg h (by positivity : (0 : ℝ) ≤ 2 * t)
  linarith

end Form

theorem weightedInner_self_nonneg {n : ℕ} {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (y : ι → EuclideanSpace ℝ (Fin n)) : 0 ≤ weightedInner B y y := by
  have h : ∀ r, 0 ≤ ∑ k, ∑ j, B k j * (y k r * y j r) := by
    intro r
    have := hB.dotProduct_mulVec_nonneg (fun k ↦ y k r)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at this
    refine this.trans_eq (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  calc 0 ≤ ∑ r, ∑ k, ∑ j, B k j * (y k r * y j r) := Finset.sum_nonneg fun r _ ↦ h r
    _ = weightedInner B y y := by
      simp only [weightedInner, PiLp.inner_apply, Real.inner_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]

section Identities

variable (B : Matrix (Fin 3) (Fin 3) ℝ)

theorem sum_inner_eq_weightedInner_weightedLaplacian (h10 : B 1 0 = B 0 1)
    (h21 : B 2 1 = B 1 2) (h02 : B 0 2 = B 2 0) (hD : sixteenAreaSq B ≠ 0) (w z : Fin 3 → F)
    (hz : z 0 + z 1 + z 2 = 0) :
    ⟪w 0, z 0⟫ + ⟪w 1, z 1⟫ + ⟪w 2, z 2⟫ = weightedInner B (weightedLaplacian B w) z := by
  have h2 : z 2 = -(z 0 + z 1) := eq_neg_of_add_eq_zero_right hz
  simp only [weightedInner, weightedLaplacian, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h2, h10, h21,
    h02, inner_add_right, inner_sub_left,
    inner_neg_right, real_inner_smul_left, edgeWeight]
  generalize hDdef : sixteenAreaSq B = D at hD ⊢
  field_simp
  subst hDdef
  simp only [sixteenAreaSq, sqDist]
  ring

theorem weightedInner_weightedLaplacian (h10 : B 1 0 = B 0 1) (h21 : B 2 1 = B 1 2)
    (h02 : B 0 2 = B 2 0) (hD : sixteenAreaSq B ≠ 0) (w : Fin 3 → F) :
    weightedInner B (weightedLaplacian B w) (weightedLaplacian B w) =
      edgeWeight B 0 1 2 * ‖w 0 - w 1‖ ^ 2 + edgeWeight B 1 2 0 * ‖w 1 - w 2‖ ^ 2 +
        edgeWeight B 2 0 1 * ‖w 2 - w 0‖ ^ 2 := by
  have e3 : w 2 - w 0 = -((w 0 - w 1) + (w 1 - w 2)) := by abel
  simp only [weightedInner, weightedLaplacian, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e3]
  generalize w 0 - w 1 = e₁
  generalize w 1 - w 2 = e₂
  simp only [← real_inner_self_eq_norm_sq, h10, h21, h02, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm e₁ e₂, edgeWeight]
  generalize hDdef : sixteenAreaSq B = D at hD ⊢
  field_simp
  subst hDdef
  simp only [sixteenAreaSq, sqDist]
  ring

theorem edge_sum_eq_weightedInner (h10 : B 1 0 = B 0 1) (h21 : B 2 1 = B 1 2)
    (h02 : B 0 2 = B 2 0) (hD : sixteenAreaSq B ≠ 0) (z : Fin 3 → F)
    (hz : z 0 + z 1 + z 2 = 0) (y : Fin 3 → F)
    (hy : ∀ i, y i = B i 0 • z 0 + B i 1 • z 1 + B i 2 • z 2) :
    edgeWeight B 0 1 2 * ‖y 0 - y 1‖ ^ 2 + edgeWeight B 1 2 0 * ‖y 1 - y 2‖ ^ 2 +
      edgeWeight B 2 0 1 * ‖y 2 - y 0‖ ^ 2 = weightedInner B z z := by
  have h2 : z 2 = -(z 0 + z 1) := eq_neg_of_add_eq_zero_right hz
  simp only [hy, weightedInner, Fin.sum_univ_three, ← real_inner_self_eq_norm_sq, h2, h10, h21,
    h02, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (z 0) (z 1),
    edgeWeight]
  generalize hDdef : sixteenAreaSq B = D at hD ⊢
  field_simp
  subst hDdef
  simp only [sixteenAreaSq, sqDist]
  ring

theorem sum_inner_eq_weightedInner (h10 : B 1 0 = B 0 1) (h21 : B 2 1 = B 1 2)
    (h02 : B 0 2 = B 2 0) (z y : Fin 3 → F)
    (hy : ∀ i, y i = B i 0 • z 0 + B i 1 • z 1 + B i 2 • z 2) :
    ⟪y 0, z 0⟫ + ⟪y 1, z 1⟫ + ⟪y 2, z 2⟫ = weightedInner B z z := by
  simp only [hy, weightedInner, Fin.sum_univ_three, h10, h21, h02, inner_add_left,
    real_inner_smul_left, real_inner_comm (z 0) (z 1), real_inner_comm (z 0) (z 2),
    real_inner_comm (z 1) (z 2)]

end Identities

end B0172
