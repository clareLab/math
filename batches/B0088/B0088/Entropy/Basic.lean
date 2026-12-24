module

public import B0088.Kernel.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace B0088

open Matrix Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def IsDensityMatrix (ρ : Matrix ι ι ℝ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

omit [DecidableEq ι] in
def IsSelfAdjointContraction (O : Matrix ι ι ℝ) : Prop :=
  (∀ a b, O a b = O b a) ∧ ∀ v : ι → ℝ, ∑ a, (∑ b, O a b * v b) ^ 2 ≤ ∑ a, v a ^ 2

noncomputable def vonNeumannEntropy (A : Matrix ι ι ℝ) : ℝ :=
  if h : A.IsHermitian then ∑ j, negMulLog (h.eigenvalues j) else 0

theorem vonNeumannEntropy_eq {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    vonNeumannEntropy A = ∑ j, negMulLog (h.eigenvalues j) :=
  by simp only [vonNeumannEntropy, h, ↓reduceDIte]

omit [DecidableEq ι] in
theorem sum_comm_cycle {F : ι → ι → ι → ℝ} :
    ∑ a, ∑ b, ∑ k, F a b k = ∑ k, ∑ a, ∑ b, F a b k :=
  calc ∑ a, ∑ b, ∑ k, F a b k = ∑ a, ∑ k, ∑ b, F a b k := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k, ∑ a, ∑ b, F a b k := sum_comm

variable {U : Matrix ι ι ℝ}

theorem sum_mul_col_of_mem_unitaryGroup (hU : U ∈ Matrix.unitaryGroup ι ℝ) (j k : ι) :
    ∑ a, U a j * U a k = if j = k then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hU) j) k
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h

theorem sum_mul_row_of_mem_unitaryGroup (hU : U ∈ Matrix.unitaryGroup ι ℝ) (a b : ι) :
    ∑ k, U a k * U b k = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hU) a) b
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h

theorem sum_sum_mul_row (hU : U ∈ Matrix.unitaryGroup ι ℝ) (f : ι → ι → ℝ) :
    ∑ a, ∑ b, f a b * ∑ k, U a k * U b k = ∑ a, f a a := by
  simp [sum_mul_row_of_mem_unitaryGroup hU]

theorem sum_sq_sum_mul_of_mem_unitaryGroup (hU : U ∈ Matrix.unitaryGroup ι ℝ) (v : ι → ℝ) :
    ∑ k, (∑ a, U a k * v a) ^ 2 = ∑ a, v a ^ 2 := by
  calc ∑ k, (∑ a, U a k * v a) ^ 2 = ∑ k, ∑ a, ∑ b, v a * v b * (U a k * U b k) := by
        refine sum_congr rfl fun k _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ = ∑ a, ∑ b, v a * v b * ∑ k, U a k * U b k := by
        rw [← sum_comm_cycle]
        simp only [mul_sum]
    _ = ∑ a, v a ^ 2 := by
        rw [sum_sum_mul_row hU]
        exact sum_congr rfl fun a _ => by ring

theorem sum_mul_sum_mul_of_mem_unitaryGroup (hU : U ∈ Matrix.unitaryGroup ι ℝ) (v : ι → ℝ)
    (a : ι) : ∑ k, U a k * ∑ b, U b k * v b = v a := by
  calc ∑ k, U a k * ∑ b, U b k * v b = ∑ b, v b * ∑ k, U a k * U b k := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => by ring
    _ = v a := by simp [sum_mul_row_of_mem_unitaryGroup hU]

theorem mem_unitaryGroup_eigenvectorUnitary {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    (h.eigenvectorUnitary : Matrix ι ι ℝ) ∈ Matrix.unitaryGroup ι ℝ :=
  h.eigenvectorUnitary.2

theorem sum_mul_eigenvector {A : Matrix ι ι ℝ} (h : A.IsHermitian) (k a : ι) :
    ∑ c, A a c * (h.eigenvectorUnitary : Matrix ι ι ℝ) c k =
      h.eigenvalues k * (h.eigenvectorUnitary : Matrix ι ι ℝ) a k := by
  have e := congrFun (h.mulVec_eigenvectorBasis k) a
  simpa [mulVec, dotProduct] using e

theorem entry_eq_sum_eigenvalues {A : Matrix ι ι ℝ} (h : A.IsHermitian) (a b : ι) :
    A a b = ∑ k, h.eigenvalues k * ((h.eigenvectorUnitary : Matrix ι ι ℝ) a k *
      (h.eigenvectorUnitary : Matrix ι ι ℝ) b k) := by
  have hU := mem_unitaryGroup_eigenvectorUnitary h
  calc A a b = ∑ c, A a c * ∑ k, (h.eigenvectorUnitary : Matrix ι ι ℝ) c k *
        (h.eigenvectorUnitary : Matrix ι ι ℝ) b k := by
        simp only [sum_mul_row_of_mem_unitaryGroup hU, mul_ite, mul_one, mul_zero, sum_ite_eq',
          mem_univ, ite_true]
    _ = ∑ k, (∑ c, A a c * (h.eigenvectorUnitary : Matrix ι ι ℝ) c k) *
        (h.eigenvectorUnitary : Matrix ι ι ℝ) b k := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun c _ => by ring
    _ = _ := sum_congr rfl fun k _ => by rw [sum_mul_eigenvector h]; ring

theorem quadratic_eigenvector {A : Matrix ι ι ℝ} (h : A.IsHermitian) (k : ι) :
    ∑ a, ∑ b, (h.eigenvectorUnitary : Matrix ι ι ℝ) a k * A a b *
      (h.eigenvectorUnitary : Matrix ι ι ℝ) b k = h.eigenvalues k := by
  have hU := mem_unitaryGroup_eigenvectorUnitary h
  calc ∑ a, ∑ b, (h.eigenvectorUnitary : Matrix ι ι ℝ) a k * A a b *
        (h.eigenvectorUnitary : Matrix ι ι ℝ) b k
      = ∑ a, (h.eigenvectorUnitary : Matrix ι ι ℝ) a k *
        ∑ b, A a b * (h.eigenvectorUnitary : Matrix ι ι ℝ) b k := by
        simp only [mul_sum, mul_assoc]
    _ = h.eigenvalues k * ∑ a, (h.eigenvectorUnitary : Matrix ι ι ℝ) a k *
        (h.eigenvectorUnitary : Matrix ι ι ℝ) a k := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by rw [sum_mul_eigenvector h]; ring
    _ = h.eigenvalues k := by rw [sum_mul_col_of_mem_unitaryGroup hU k k]; simp

theorem sum_eigenvalues {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    ∑ j, h.eigenvalues j = A.trace := by
  have e := h.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at e
  exact e.symm

theorem IsDensityMatrix.eigenvalues_nonneg {ρ : Matrix ι ι ℝ} (hρ : IsDensityMatrix ρ) (j : ι) :
    0 ≤ hρ.1.1.eigenvalues j :=
  hρ.1.eigenvalues_nonneg j

theorem IsDensityMatrix.sum_eigenvalues {ρ : Matrix ι ι ℝ} (hρ : IsDensityMatrix ρ) :
    ∑ j, hρ.1.1.eigenvalues j = 1 := by
  rw [B0088.sum_eigenvalues, hρ.2]

theorem IsDensityMatrix.eigenvalues_le_one {ρ : Matrix ι ι ℝ} (hρ : IsDensityMatrix ρ) (j : ι) :
    hρ.1.1.eigenvalues j ≤ 1 :=
  calc hρ.1.1.eigenvalues j ≤ ∑ i, hρ.1.1.eigenvalues i :=
        single_le_sum (fun i _ => hρ.eigenvalues_nonneg i) (mem_univ j)
    _ = 1 := hρ.sum_eigenvalues

theorem vonNeumannEntropy_nonneg {ρ : Matrix ι ι ℝ} (hρ : IsDensityMatrix ρ) :
    0 ≤ vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq hρ.1.1]
  exact sum_nonneg fun j _ => negMulLog_nonneg (hρ.eigenvalues_nonneg j) (hρ.eigenvalues_le_one j)

theorem vonNeumannEntropy_le_log_card {ρ : Matrix ι ι ℝ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤ Real.log (Fintype.card ι) := by
  rw [vonNeumannEntropy_eq hρ.1.1]
  have hN : (0 : ℝ) < Fintype.card ι := by
    rcases (Fintype.card ι).eq_zero_or_pos with h0 | h0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      have h1 := hρ.2
      simp [Matrix.trace] at h1
    · exact_mod_cast h0
  have hJ := concaveOn_negMulLog.le_map_sum (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := hρ.1.1.eigenvalues) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN.ne'])
    (fun j _ => Set.mem_Ici.mpr (hρ.eigenvalues_nonneg j))
  simp only [smul_eq_mul, ← mul_sum, hρ.sum_eigenvalues, mul_one] at hJ
  have h3 : negMulLog (Fintype.card ι : ℝ)⁻¹ =
      (Fintype.card ι : ℝ)⁻¹ * Real.log (Fintype.card ι) := by
    rw [negMulLog, Real.log_inv]
    ring
  rw [h3] at hJ
  have h2 : (Fintype.card ι : ℝ)⁻¹ * ∑ j, negMulLog (hρ.1.1.eigenvalues j) ≤
      (Fintype.card ι : ℝ)⁻¹ * Real.log (Fintype.card ι) := by
    linarith
  exact le_of_mul_le_mul_left h2 (inv_pos.mpr hN)

end B0088
