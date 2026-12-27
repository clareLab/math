module

public import B0118.Laplacian.Reduction
public import B0118.Matrix.OperatorLipschitz

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n : ℕ}

theorem dirichletEnergy_le_of_posSemidef {v w : Matrix (Fin n) (Fin n) ℝ} (hv : v.IsSymm)
    (hw : w.IsSymm) (h : (laplacian w - laplacian v).PosSemidef) (g : Fin n → ℝ) :
    dirichletEnergy v g ≤ dirichletEnergy w g := by
  have h1 := h.dotProduct_mulVec_nonneg g
  simp only [star_trivial] at h1
  rw [sub_mulVec, dotProduct_sub, dotProduct_laplacian_mulVec w hw,
    dotProduct_laplacian_mulVec v hv] at h1
  linarith

theorem degree_le_of_posSemidef {v w : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v)
    (hw : IsWeight w) (h : (laplacian w - laplacian v).PosSemidef) (x : Fin n) :
    ∑ j, v x j ≤ ∑ j, w x j := by
  have h1 : 0 ≤ (laplacian w - laplacian v) x x := h.diag_nonneg
  simp only [laplacian, Matrix.sub_apply, diagonal_apply_eq, hv.2.1 x, hw.2.1 x] at h1
  linarith

theorem sum_mul_frobeniusSq_eq (u : Matrix (Fin n) (Fin n) ℝ) {E κ : Type} [Fintype E]
    [Fintype κ] (F : Fin n → Matrix E κ ℂ) :
    ∑ i, ∑ j, u i j * frobeniusSq (F i - F j) =
      2 * ∑ e, ∑ f, (dirichletEnergy u (fun i => (F i e f).re) +
        dirichletEnergy u (fun i => (F i e f).im)) := by
  have hterm : ∀ i j e f, ‖(F i - F j) e f‖ ^ 2 =
      ((F i e f).re - (F j e f).re) ^ 2 + ((F i e f).im - (F j e f).im) ^ 2 := by
    intro i j e f
    rw [Complex.sq_norm, Complex.normSq_apply, Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hef : ∀ e f, 2 * (dirichletEnergy u (fun i => (F i e f).re) +
      dirichletEnergy u (fun i => (F i e f).im)) =
      ∑ i, ∑ j, u i j * (((F i e f).re - (F j e f).re) ^ 2 +
        ((F i e f).im - (F j e f).im) ^ 2) := by
    intro e f
    simp only [dirichletEnergy, mul_add, Finset.sum_add_distrib]
    ring
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, hef, frobeniusSq, hterm]
  calc ∑ i, ∑ j, ∑ e, ∑ f, u i j * (((F i e f).re - (F j e f).re) ^ 2 +
          ((F i e f).im - (F j e f).im) ^ 2)
      = ∑ i, ∑ e, ∑ j, ∑ f, u i j * (((F i e f).re - (F j e f).re) ^ 2 +
          ((F i e f).im - (F j e f).im) ^ 2) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e, ∑ i, ∑ j, ∑ f, u i j * (((F i e f).re - (F j e f).re) ^ 2 +
          ((F i e f).im - (F j e f).im) ^ 2) := Finset.sum_comm
    _ = ∑ e, ∑ i, ∑ f, ∑ j, u i j * (((F i e f).re - (F j e f).re) ^ 2 +
          ((F i e f).im - (F j e f).im) ^ 2) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e, ∑ f, ∑ i, ∑ j, u i j * (((F i e f).re - (F j e f).re) ^ 2 +
          ((F i e f).im - (F j e f).im) ^ 2) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_restrictWeight_frobeniusSq_le {v w : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v)
    (hw : IsWeight w) (h : (laplacian w - laplacian v).PosSemidef) (l : List (Fin n))
    {E κ : Type} [Fintype E] [Fintype κ] (F : Fin n → Matrix E κ ℂ) :
    ∑ i, ∑ j, restrictWeight v l i j * frobeniusSq (F i - F j) ≤
      ∑ i, ∑ j, eliminateList w l i j * frobeniusSq (F i - F j) := by
  have hvw := dirichletEnergy_le_of_posSemidef hv.1 hw.1 h
  rw [sum_mul_frobeniusSq_eq, sum_mul_frobeniusSq_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ =>
    add_le_add ?_ ?_) zero_le_two
  · exact dirichletEnergy_restrictWeight_le_eliminateList hv hw hvw l _
  · exact dirichletEnergy_restrictWeight_le_eliminateList hv hw hvw l _

end

end B0118
