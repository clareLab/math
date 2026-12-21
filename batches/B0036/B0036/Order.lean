module

public import B0031.PSD
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0036

open Matrix Function
open scoped ComplexOrder

private theorem sum_comp_le {ι τ : Type*} [Fintype ι] [Fintype τ] {e : ι → τ} (he : Injective e)
    (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) : ∑ i, g (e i) ≤ ∑ t, g t := by
  classical
  calc ∑ i, g (e i) = ∑ t ∈ Finset.univ.image e, g t := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ t, g t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hg t

variable {τ ι : Type*} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]

omit [DecidableEq τ] [DecidableEq ι] in
theorem trace_submatrix_le {A : Matrix τ τ ℂ} (hA : A.PosSemidef) {e : ι → τ} (he : Injective e) :
    (A.submatrix e e).trace.re ≤ A.trace.re := by
  show (∑ i, A (e i) (e i)).re ≤ (∑ t, A t t).re
  rw [Complex.re_sum, Complex.re_sum]
  exact sum_comp_le he (fun t => (A t t).re)
    fun t => (Complex.nonneg_iff.mp (hA.diag_nonneg (i := t))).1

omit [DecidableEq τ] [DecidableEq ι] in
theorem trace_submatrix_eq (A : Matrix τ τ ℂ) {e : ι → τ} (he : Bijective e) :
    (A.submatrix e e).trace = A.trace :=
  he.sum_comp fun t => A t t

omit [DecidableEq ι] in
private theorem trace_mul_re_nonneg {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace.re := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have hB : X = (Matrix.of fun k j => star (v k j))ᴴ * Matrix.of fun k j => star (v k j) := by
    rw [hv]
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply, star_star]
  rw [hB, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (B0031.trace_real (hY.mul_mul_conjTranspose_same _)).2

private theorem purity_mono {M N : Matrix ι ι ℂ} (hM : M.PosSemidef) (hD : (N - M).PosSemidef) :
    (M * M).trace.re ≤ (N * N).trace.re := by
  have hN : N.PosSemidef := by simpa using hM.add hD
  have key : N * N - M * M = (N - M) * N + M * (N - M) := by noncomm_ring
  have h1 := trace_mul_re_nonneg hD hN
  have h2 := trace_mul_re_nonneg hM hD
  have h3 : (N * N).trace.re - (M * M).trace.re =
      ((N - M) * N).trace.re + (M * (N - M)).trace.re := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, key, Matrix.trace_add, Complex.add_re]
  linarith

omit [DecidableEq τ] [DecidableEq ι] in
private theorem purity_submatrix_le {A : Matrix τ τ ℂ} (hA : A.IsHermitian) {e : ι → τ}
    (he : Injective e) : (A.submatrix e e * A.submatrix e e).trace.re ≤ (A * A).trace.re := by
  rw [B0031.purity_eq hA, B0031.purity_eq (hA.submatrix e)]
  calc ∑ p, ∑ p', ‖A.submatrix e e p p'‖ ^ 2 ≤ ∑ p, ∑ u', ‖A (e p) u'‖ ^ 2 :=
        Finset.sum_le_sum fun p _ =>
          sum_comp_le he (fun u' => ‖A (e p) u'‖ ^ 2) fun _ => sq_nonneg _
    _ ≤ ∑ u, ∑ u', ‖A u u'‖ ^ 2 :=
        sum_comp_le he (fun u => ∑ u', ‖A u u'‖ ^ 2)
          fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq τ] [DecidableEq ι] in
theorem purity_submatrix_eq {A : Matrix τ τ ℂ} (hA : A.IsHermitian) {e : ι → τ}
    (he : Bijective e) : (A.submatrix e e * A.submatrix e e).trace.re = (A * A).trace.re := by
  rw [B0031.purity_eq hA, B0031.purity_eq (hA.submatrix e)]
  calc ∑ p, ∑ p', ‖A.submatrix e e p p'‖ ^ 2 = ∑ p, ∑ u', ‖A (e p) u'‖ ^ 2 :=
        Finset.sum_congr rfl fun p _ => he.sum_comp fun u' => ‖A (e p) u'‖ ^ 2
    _ = ∑ u, ∑ u', ‖A u u'‖ ^ 2 := he.sum_comp fun u => ∑ u', ‖A u u'‖ ^ 2

omit [DecidableEq τ] in
theorem purity_pass {A : Matrix τ τ ℂ} (hA : A.PosSemidef) {e : ι → τ} (he : Injective e)
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (hD : (A.submatrix e e - M).PosSemidef) {l : ℝ}
    (h : (A * A).trace.re ≤ l) : (M * M).trace.re ≤ l :=
  (purity_mono hM hD).trans ((purity_submatrix_le hA.isHermitian he).trans h)

omit [Fintype τ] [Fintype ι] in
private theorem submatrix_smul_one_sub (A : Matrix τ τ ℂ) {e : ι → τ} (he : Injective e)
    (l : ℝ) :
    (l • (1 : Matrix τ τ ℂ) - A).submatrix e e = l • (1 : Matrix ι ι ℂ) - A.submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    he.eq_iff]

omit [Fintype τ] [Fintype ι] in
theorem operator_pass {A : Matrix τ τ ℂ} {e : ι → τ} (he : Injective e) {M : Matrix ι ι ℂ}
    (hD : (A.submatrix e e - M).PosSemidef) {l : ℝ}
    (h : (l • (1 : Matrix τ τ ℂ) - A).PosSemidef) :
    (l • (1 : Matrix ι ι ℂ) - M).PosSemidef := by
  have h1 : (l • (1 : Matrix ι ι ℂ) - A.submatrix e e).PosSemidef := by
    have := h.submatrix e
    rwa [submatrix_smul_one_sub A he l] at this
  have := h1.add hD
  rwa [sub_add_sub_cancel] at this

omit [Fintype τ] [Fintype ι] in
theorem operator_back {A : Matrix τ τ ℂ} {e : ι → τ} (he : Bijective e) {l : ℝ}
    (h : (l • (1 : Matrix ι ι ℂ) - A.submatrix e e).PosSemidef) :
    (l • (1 : Matrix τ τ ℂ) - A).PosSemidef := by
  rw [← Matrix.posSemidef_submatrix_equiv (Equiv.ofBijective e he),
    submatrix_smul_one_sub A (Equiv.ofBijective e he).injective l]
  exact h

omit [Fintype ι] [DecidableEq ι] in
theorem sub_partial_posSemidef {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (G : V → Matrix ι ι ℂ) (hG : ∀ v, (G v).PosSemidef) {f : Q → V} (hf : Injective f) :
    (∑ v, G v - ∑ q, G (f q)).PosSemidef := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.image f) G, Finset.sum_image hf.injOn,
    add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ fun v _ => hG v

end B0036
