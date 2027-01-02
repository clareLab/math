module

public import B0189.TracialRank.Tensor

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Statements
open scoped ComplexOrder InnerProductSpace

variable {A : Type} [CStarAlgebra A] (τ : TracialState A)

def Close (X Y : A) (r : ℝ) : Prop :=
  ∀ W : A, ‖W‖ ≤ 1 → ‖τ.toLinearMap (W * (X - Y))‖ ≤ r

theorem contraction_mul {X Y : A} (h : ‖X‖ ≤ 1) (k : ‖Y‖ ≤ 1) : ‖X * Y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul h k (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem norm_one_bound : ‖(1 : A)‖ ≤ 1 := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg (1 : A) zero_le_one).2 le_rfl

theorem trace_bound (W x : A) (h : ‖W‖ ≤ 1) :
    ‖τ.toLinearMap (W * (star x * x))‖ ≤ (τ.toLinearMap (star x * x)).re := by
  let f := τ.toTracialFunctional
  have he := re_le_of_mem_hermitianSquares τ.toLinearMap τ.nonneg
    (norm_sq_smul_one_sub_mem W) (star x)
  have hn : ‖f.toPreGNS (W * star x)‖ ≤ ‖f.toPreGNS (star x)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [f.norm_toPreGNS_sq, f.norm_toPreGNS_sq]
    exact he.trans (mul_le_of_le_one_left
      (Complex.le_def.mp (τ.nonneg (star x))).1 (by nlinarith [norm_nonneg W]))
  have hu := (norm_inner_le_norm (𝕜 := ℂ) (f.toPreGNS (star x))
    (f.toPreGNS (W * star x))).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  rw [← sq, f.norm_toPreGNS_sq, f.inner_toPreGNS, star_star] at hu
  rw [← mul_assoc, τ.map_mul_comm, τ.map_mul_comm (star x)]
  exact hu

theorem trace_bound_positive (W X : A) (h : ‖W‖ ≤ 1) (hx : X ∈ hermitianSquares A) :
    ‖τ.toLinearMap (W * X)‖ ≤ (τ.toLinearMap X).re := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact trace_bound τ W y h
  | zero => simp
  | add x y _ _ ih ik =>
    rw [mul_add, map_add, map_add, Complex.add_re]
    exact (norm_add_le _ _).trans (add_le_add ih ik)

theorem trace_norm_le (X : A) : ‖τ.toLinearMap X‖ ≤ ‖X‖ := by
  let f := τ.toTracialFunctional
  have he := re_le_of_mem_hermitianSquares τ.toLinearMap τ.nonneg
    (norm_sq_smul_one_sub_mem X) 1
  rw [star_one, mul_one, mul_one, τ.map_one, Complex.one_re, mul_one] at he
  have h : ‖f.toPreGNS X‖ ≤ ‖X‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [f.norm_toPreGNS_sq]
    exact he
  have h1 : ‖f.toPreGNS 1‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [f.norm_toPreGNS_sq, star_one, one_mul, f.map_one, Complex.one_re, one_pow]
  have hu := norm_inner_le_norm (𝕜 := ℂ) (f.toPreGNS 1) (f.toPreGNS X)
  rw [f.inner_toPreGNS, star_one, one_mul, h1, one_mul] at hu
  exact hu.trans h

theorem close_of_norm {X Y : A} {r : ℝ} (h : ‖X - Y‖ ≤ r) : Close τ X Y r := by
  intro W hw
  exact (trace_norm_le τ _).trans ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hw).trans h))

namespace Close

variable {τ} {X Y Z U V : A} {r s : ℝ}

theorem symm (h : Close τ X Y r) : Close τ Y X r := by
  intro W hw
  rw [← neg_sub X, mul_neg, map_neg, norm_neg]
  exact h W hw

theorem mono (h : Close τ X Y r) (he : r ≤ s) : Close τ X Y s :=
  fun W hw => (h W hw).trans he

theorem trans (h : Close τ X Y r) (g : Close τ Y Z s) : Close τ X Z (r + s) := by
  intro W hw
  rw [← sub_add_sub_cancel X Y Z, mul_add, map_add]
  exact (norm_add_le _ _).trans (add_le_add (h W hw) (g W hw))

theorem neg (h : Close τ X Y r) : Close τ (-X) (-Y) r := by
  intro W hw
  rw [neg_sub_neg]
  exact h.symm W hw

theorem left (h : Close τ X Y r) (hu : ‖U‖ ≤ 1) : Close τ (U * X) (U * Y) r := by
  intro W hw
  rw [← mul_sub, ← mul_assoc]
  exact h _ (contraction_mul hw hu)

theorem right (h : Close τ X Y r) (hu : ‖U‖ ≤ 1) : Close τ (X * U) (Y * U) r := by
  intro W hw
  rw [← sub_mul, ← mul_assoc, τ.map_mul_comm, ← mul_assoc]
  exact h _ (contraction_mul hu hw)

theorem mul (h : Close τ X Y r) (g : Close τ U V s) (hu : ‖U‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    Close τ (X * U) (Y * V) (r + s) := (h.right hu).trans (g.left hy)

theorem trace (h : Close τ X Y r) :
    |(τ.toLinearMap X).re - (τ.toLinearMap Y).re| ≤ r := by
  have he := h 1 norm_one_bound
  rw [one_mul, map_sub] at he
  exact (Complex.abs_re_le_norm _).trans he

end Close

end B0189.MagicSquare

end
