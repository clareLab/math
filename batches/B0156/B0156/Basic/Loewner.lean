module

public import B0156.Basic.LocalTerm

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
lemma smul_le_smul_of_nonneg_real {A B : Matrix ι ι ℂ} (h : A ≤ B) {c : ℝ} (hc : 0 ≤ c) :
    (c : ℂ) • A ≤ (c : ℂ) • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul (Complex.zero_le_real.mpr hc)

omit [Fintype ι] in
lemma smul_one_le_smul_one {r r' : ℝ} (h : r ≤ r') :
    (r : ℂ) • (1 : Matrix ι ι ℂ) ≤ (r' : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr h))

omit [Fintype ι] [DecidableEq ι] in
lemma real_smul_smul (c d : ℝ) (X : Matrix ι ι ℂ) :
    (c : ℂ) • (d : ℂ) • X = ((c * d : ℝ) : ℂ) • X := by
  rw [smul_smul, Complex.ofReal_mul]

omit [DecidableEq ι] in
lemma re_dotProduct_star_self_nonneg (v : ι → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine sum_nonneg fun x _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (v x).re, sq_nonneg (v x).im]

lemma re_dotProduct_star_self_pos {v : ι → ℂ} (hv : v ≠ 0) : 0 < (star v ⬝ᵥ v).re := by
  have h := (PosDef.one (n := ι) (R := ℂ)).dotProduct_mulVec_pos hv
  rw [one_mulVec] at h
  simpa using (Complex.lt_def.mp h).1

lemma le_of_smul_one_le_of_eigen {X : Matrix ι ι ℂ} {a c : ℝ} (h : (a : ℂ) • 1 ≤ X) {v : ι → ℂ}
    (hv : v ≠ 0) (hc : X *ᵥ v = (c : ℂ) • v) : a ≤ c := by
  have h0 := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, hc, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul] at h0
  have h1 := (Complex.le_def.mp h0).1
  simp only [Complex.zero_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h1
  have := re_dotProduct_star_self_pos hv
  nlinarith

lemma le_of_le_smul_one_of_eigen {X : Matrix ι ι ℂ} {b c : ℝ} (h : X ≤ (b : ℂ) • 1) {v : ι → ℂ}
    (hv : v ≠ 0) (hc : X *ᵥ v = (c : ℂ) • v) : c ≤ b := by
  have h0 := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, hc, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul] at h0
  have h1 := (Complex.le_def.mp h0).1
  simp only [Complex.zero_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h1
  have := re_dotProduct_star_self_pos hv
  nlinarith

omit [DecidableEq ι] in
lemma pos_of_posDef_of_eigen {X : Matrix ι ι ℂ} (hX : X.PosDef) {a : ℝ} {v : ι → ℂ}
    (hv : v ≠ 0) (h : X *ᵥ v = (a : ℂ) • v) : 0 < a := by
  have h0 := hX.dotProduct_mulVec_pos hv
  rw [h, dotProduct_smul, smul_eq_mul] at h0
  have h1 := (Complex.lt_def.mp h0).1
  simp only [Complex.zero_re, Complex.re_ofReal_mul] at h1
  have := re_dotProduct_star_self_nonneg v
  by_contra hneg
  push Not at hneg
  nlinarith

lemma smul_one_le_hamiltonian {M : TwoQubitMatrix} {a : ℝ} (ha : (a : ℂ) • 1 ≤ M)
    (H : Finset (Fin n × Fin n)) (hH : DistinctPairs H) (w : Fin n × Fin n → ℝ)
    (hw : ∀ T, 0 ≤ w T) :
    (((∑ T ∈ H, w T) * a : ℝ) : ℂ) • (1 : Operator n) ≤ hamiltonian M H w := by
  have e : (((∑ T ∈ H, w T) * a : ℝ) : ℂ) • (1 : Operator n) =
      ∑ T ∈ H, (w T : ℂ) • localTerm ((a : ℂ) • 1) T.1 T.2 := by
    rw [sum_mul, Complex.ofReal_sum, sum_smul]
    refine sum_congr rfl fun T hT => ?_
    rw [localTerm_smul, localTerm_one (hH T hT), smul_smul, Complex.ofReal_mul]
  rw [e, hamiltonian]
  exact sum_le_sum fun T hT => smul_le_smul_of_nonneg_real (localTerm_mono ha (hH T hT)) (hw T)

lemma hamiltonian_le_smul_one {M : TwoQubitMatrix} {b : ℝ} (hb : M ≤ (b : ℂ) • 1)
    (H : Finset (Fin n × Fin n)) (hH : DistinctPairs H) (w : Fin n × Fin n → ℝ)
    (hw : ∀ T, 0 ≤ w T) :
    hamiltonian M H w ≤ (((∑ T ∈ H, w T) * b : ℝ) : ℂ) • (1 : Operator n) := by
  have e : (((∑ T ∈ H, w T) * b : ℝ) : ℂ) • (1 : Operator n) =
      ∑ T ∈ H, (w T : ℂ) • localTerm ((b : ℂ) • 1) T.1 T.2 := by
    rw [sum_mul, Complex.ofReal_sum, sum_smul]
    refine sum_congr rfl fun T hT => ?_
    rw [localTerm_smul, localTerm_one (hH T hT), smul_smul, Complex.ofReal_mul]
  rw [e, hamiltonian]
  exact sum_le_sum fun T hT => smul_le_smul_of_nonneg_real (localTerm_mono hb (hH T hT)) (hw T)

lemma hamiltonian_eq_single (M : TwoQubitMatrix) {H : Finset (Fin n × Fin n)} {T₀ : Fin n × Fin n}
    (hT₀ : T₀ ∈ H) (z : ℝ) :
    hamiltonian M H (fun T => if T = T₀ then z else 0) = (z : ℂ) • localTerm M T₀.1 T₀.2 := by
  rw [hamiltonian, sum_eq_single T₀]
  · simp
  · intro T _ hT
    simp [hT]
  · intro h
    exact absurd hT₀ h

lemma hamiltonian_eq_zero (M : TwoQubitMatrix) {H : Finset (Fin n × Fin n)}
    {w : Fin n × Fin n → ℝ} (hw : ∀ T ∈ H, w T = 0) : hamiltonian M H w = 0 := by
  rw [hamiltonian]
  exact sum_eq_zero fun T hT => by simp [hw T hT]

end B0156
