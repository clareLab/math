module

public import B0110.PartialTrace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Series

variable {T : Type} [Fintype T] [DecidableEq T]

def logSeriesTerm (a : ℝ) (B : Matrix T T ℂ) (k : ℕ) : Matrix T T ℂ :=
  ((k + 1 : ℂ)⁻¹) • (1 - (a : ℂ) • B) ^ (k + 1)

def logSeries (a : ℝ) (B : Matrix T T ℂ) : Matrix T T ℂ :=
  -((Real.log a : ℂ) • 1) - ∑' k, logSeriesTerm a B k

theorem sub_smul_mulVec_of_eigen {B : Matrix T T ℂ} {e : T → ℂ} {l : ℝ}
    (h : B *ᵥ e = (l : ℂ) • e) (a : ℝ) :
    (1 - (a : ℂ) • B) *ᵥ e = (((1 - a * l) : ℝ) : ℂ) • e := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, h, smul_smul]
  push_cast
  rw [sub_smul, one_smul]

theorem pow_mulVec_of_eigen {B : Matrix T T ℂ} {e : T → ℂ} {l : ℝ} (h : B *ᵥ e = (l : ℂ) • e)
    (a : ℝ) (n : ℕ) : (1 - (a : ℂ) • B) ^ n *ᵥ e = (((1 - a * l) ^ n : ℝ) : ℂ) • e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mulVec_mulVec, sub_smul_mulVec_of_eigen h, mulVec_smul, ih, smul_smul]
    congr 1
    push_cast
    ring

theorem logSeriesTerm_eq {B : Matrix T T ℂ} (hB : B.IsHermitian) (a : ℝ) (k : ℕ) :
    logSeriesTerm a B k = ∑ j, ((((1 - a * hB.eigenvalues j) ^ (k + 1) / (k + 1) : ℝ)) : ℂ) •
      vecMulVec ⇑(hB.eigenvectorBasis j) (star ⇑(hB.eigenvectorBasis j)) := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hB
  unfold logSeriesTerm
  rw [eq_sum_of_mulVec_eq he.compl fun j => pow_mulVec_of_eigen (he.eigen j) a (k + 1),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

theorem hasSum_logSeriesTerm {B : Matrix T T ℂ} (hB : B.IsHermitian) {a : ℝ}
    (h : ∀ j, |1 - a * hB.eigenvalues j| < 1) :
    HasSum (fun k => logSeriesTerm a B k) (∑ j, ((-Real.log (a * hB.eigenvalues j) : ℝ) : ℂ) •
      vecMulVec ⇑(hB.eigenvectorBasis j) (star ⇑(hB.eigenvectorBasis j))) := by
  simp only [logSeriesTerm_eq hB]
  refine hasSum_sum fun j _ => ?_
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (h j)
  rw [sub_sub_cancel] at h1
  exact (Complex.hasSum_ofReal.2 h1).smul_const _

theorem one_eq_sum_vecMulVec {B : Matrix T T ℂ} (hB : B.IsHermitian) :
    (1 : Matrix T T ℂ) =
      ∑ j, vecMulVec ⇑(hB.eigenvectorBasis j) (star ⇑(hB.eigenvectorBasis j)) := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hB
  have h := eq_sum_of_mulVec_eq (M := 1) (c := fun _ => 1) he.compl fun j => by
    rw [one_mulVec, one_smul]
  simpa only [one_smul] using h

theorem matrixLog_eq_logSeries {B : Matrix T T ℂ} (hB : B.IsHermitian) {a : ℝ} (ha : 0 < a)
    (h : ∀ j, |1 - a * hB.eigenvalues j| < 1) : matrixLog B = logSeries a B := by
  have hpos : ∀ j, 0 < hB.eigenvalues j := fun j => by
    have h1 := (abs_lt.1 (h j)).2
    have h2 : 0 < a * hB.eigenvalues j := by linarith
    exact pos_of_mul_pos_right h2 ha.le
  unfold logSeries
  rw [(hasSum_logSeriesTerm hB h).tsum_eq, one_eq_sum_vecMulVec hB, matrixLog,
    matrixFunction_of_isHermitian _ hB, Finset.smul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_mul ha.ne' (hpos j).ne', ← neg_smul, ← sub_smul]
  congr 1
  push_cast
  ring

def eigenvectorMatrix {B : Matrix T T ℂ} (hB : B.IsHermitian) : Matrix T T ℂ :=
  Matrix.of fun i j => ⇑(hB.eigenvectorBasis j) i

theorem star_eigenvectorMatrix_mul {B : Matrix T T ℂ} (hB : B.IsHermitian) :
    star (eigenvectorMatrix hB) * eigenvectorMatrix hB = 1 := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hB
  ext j k
  rw [Matrix.one_apply, ← he.orth j k]
  simp only [Matrix.mul_apply, Matrix.star_apply, eigenvectorMatrix, Matrix.of_apply, dotProduct,
    Pi.star_apply]

theorem eigenvectorMatrix_mul_star {B : Matrix T T ℂ} (hB : B.IsHermitian) :
    eigenvectorMatrix hB * star (eigenvectorMatrix hB) = 1 := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hB
  ext u u'
  rw [Matrix.one_apply, ← he.compl u u']
  simp only [Matrix.mul_apply, Matrix.star_apply, eigenvectorMatrix, Matrix.of_apply]

theorem star_eigenvectorMatrix_mul_mul {B : Matrix T T ℂ} (hB : B.IsHermitian) :
    star (eigenvectorMatrix hB) * B * eigenvectorMatrix hB =
      diagonal fun j => (hB.eigenvalues j : ℂ) := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hB
  have hBU : B * eigenvectorMatrix hB =
      Matrix.of fun i k => (hB.eigenvalues k : ℂ) * ⇑(hB.eigenvectorBasis k) i := by
    ext i k
    have h := congrFun (he.eigen k) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp only [Matrix.mul_apply, eigenvectorMatrix, Matrix.of_apply]
    exact h
  rw [Matrix.mul_assoc, hBU]
  ext j k
  have h := he.orth j k
  have h2 : (star (eigenvectorMatrix hB) * Matrix.of fun i k =>
      (hB.eigenvalues k : ℂ) * ⇑(hB.eigenvectorBasis k) i) j k =
      (hB.eigenvalues k : ℂ) * (star ⇑(hB.eigenvectorBasis j) ⬝ᵥ ⇑(hB.eigenvectorBasis k)) := by
    simp only [Matrix.mul_apply, Matrix.star_apply, eigenvectorMatrix, Matrix.of_apply, dotProduct,
      Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, h, diagonal_apply]
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp [hjk]

end Series

section Norm

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {T : Type} [Fintype T] [DecidableEq T]

def logSeriesDomain (U : Matrix T T ℂ) (a q : ℝ) : Set (Matrix T T ℂ) :=
  {B | ‖star U * (1 - (a : ℂ) • B) * U‖ < q}

theorem isOpen_logSeriesDomain (U : Matrix T T ℂ) (a q : ℝ) :
    IsOpen (logSeriesDomain U a q) := by
  have h : Continuous fun B : Matrix T T ℂ => star U * (1 - (a : ℂ) • B) * U := by fun_prop
  exact isOpen_lt h.norm continuous_const

theorem conj_pow {U : Matrix T T ℂ} (h1 : star U * U = 1) (h2 : U * star U = 1)
    (N : Matrix T T ℂ) (n : ℕ) : (U * N * star U) ^ n = U * N ^ n * star U := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, h2]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, h1, Matrix.one_mul]

theorem norm_logSeriesTerm_le {U : Matrix T T ℂ} (h1 : star U * U = 1) (h2 : U * star U = 1)
    {a q : ℝ} {B : Matrix T T ℂ} (hB : B ∈ logSeriesDomain U a q) (k : ℕ) :
    ‖logSeriesTerm a B k‖ ≤ ‖U‖ * ‖star U‖ * q ^ (k + 1) := by
  set N := star U * (1 - (a : ℂ) • B) * U with hN
  have hq : ‖N‖ < q := hB
  have hM : (1 - (a : ℂ) • B) = U * N * star U := by
    rw [hN]
    simp only [Matrix.mul_assoc]
    rw [h2, Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hk : ‖((k + 1 : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv]
    have hn : ‖(k + 1 : ℂ)‖ = k + 1 := by
      have h := Complex.norm_of_nonneg (r := (k + 1 : ℝ)) (by positivity)
      push_cast at h
      exact h
    rw [hn]
    exact inv_le_one_of_one_le₀ (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  have e1 : ‖U * N ^ (k + 1) * star U‖ ≤ ‖U‖ * ‖star U‖ * q ^ (k + 1) := by
    calc ‖U * N ^ (k + 1) * star U‖ ≤ ‖U * N ^ (k + 1)‖ * ‖star U‖ := norm_mul_le _ _
      _ ≤ ‖U‖ * ‖N ^ (k + 1)‖ * ‖star U‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖U‖ * q ^ (k + 1) * ‖star U‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            (norm_nonneg _)
          exact (norm_pow_le' N (Nat.succ_pos k)).trans
            (pow_le_pow_left₀ (norm_nonneg _) hq.le _)
      _ = ‖U‖ * ‖star U‖ * q ^ (k + 1) := by ring
  unfold logSeriesTerm
  rw [hM, conj_pow h1 h2]
  calc ‖((k + 1 : ℂ)⁻¹) • (U * N ^ (k + 1) * star U)‖
      ≤ ‖((k + 1 : ℂ)⁻¹)‖ * ‖U * N ^ (k + 1) * star U‖ := norm_smul_le _ _
    _ ≤ 1 * (‖U‖ * ‖star U‖ * q ^ (k + 1)) := mul_le_mul hk e1 (norm_nonneg _) zero_le_one
    _ = ‖U‖ * ‖star U‖ * q ^ (k + 1) := one_mul _

theorem summable_logSeries_bound (U : Matrix T T ℂ) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Summable fun k : ℕ => ‖U‖ * ‖star U‖ * q ^ (k + 1) := by
  have hg : Summable fun k : ℕ => q ^ (k + 1) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hq0 hq).mul_right q
  exact hg.mul_left _

theorem continuousOn_logSeries {U : Matrix T T ℂ} (h1 : star U * U = 1) (h2 : U * star U = 1)
    {a q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    ContinuousOn (logSeries a) (logSeriesDomain U a q) := by
  have hc : CompleteSpace (Matrix T T ℂ) :=
    FiniteDimensional.completeSpace (𝕜 := ℂ) (E := Matrix T T ℂ)
  have hterm : ∀ k, ContinuousOn (fun B : Matrix T T ℂ => logSeriesTerm a B k)
      (logSeriesDomain U a q) := fun k => by
    have h : Continuous fun B : Matrix T T ℂ =>
        ((k + 1 : ℂ)⁻¹) • (1 - (a : ℂ) • B) ^ (k + 1) := by fun_prop
    exact h.continuousOn
  have htsum : ContinuousOn (fun B : Matrix T T ℂ => ∑' k, logSeriesTerm a B k)
      (logSeriesDomain U a q) :=
    continuousOn_tsum hterm (summable_logSeries_bound U hq0 hq)
      fun k B hB => norm_logSeriesTerm_le h1 h2 hB k
  have hconst : ContinuousOn (fun _ : Matrix T T ℂ => -((Real.log a : ℂ) • (1 : Matrix T T ℂ)))
      (logSeriesDomain U a q) := continuousOn_const
  exact hconst.sub htsum

theorem differentiableOn_logSeries_line {U : Matrix T T ℂ} (h1 : star U * U = 1)
    (h2 : U * star U = 1) {a q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (B₀ H : Matrix T T ℂ) :
    DifferentiableOn ℂ (fun s : ℂ => logSeries a (B₀ + s • H))
      {s : ℂ | B₀ + s • H ∈ logSeriesDomain U a q} := by
  have hc : CompleteSpace (Matrix T T ℂ) :=
    FiniteDimensional.completeSpace (𝕜 := ℂ) (E := Matrix T T ℂ)
  have hline : Continuous fun s : ℂ => B₀ + s • H := by fun_prop
  have hopen : IsOpen {s : ℂ | B₀ + s • H ∈ logSeriesDomain U a q} :=
    (isOpen_logSeriesDomain U a q).preimage hline
  have hterm : ∀ k, DifferentiableOn ℂ (fun s : ℂ => logSeriesTerm a (B₀ + s • H) k)
      {s : ℂ | B₀ + s • H ∈ logSeriesDomain U a q} := fun k => by
    have h : Differentiable ℂ fun s : ℂ =>
        ((k + 1 : ℂ)⁻¹) • (1 - (a : ℂ) • (B₀ + s • H)) ^ (k + 1) := by fun_prop
    exact h.differentiableOn
  have htsum : DifferentiableOn ℂ (fun s : ℂ => ∑' k, logSeriesTerm a (B₀ + s • H) k)
      {s : ℂ | B₀ + s • H ∈ logSeriesDomain U a q} :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_logSeries_bound U hq0 hq) hterm
      hopen fun k s hs => norm_logSeriesTerm_le h1 h2 hs k
  have hconst : DifferentiableOn ℂ
      (fun _ : ℂ => -((Real.log a : ℂ) • (1 : Matrix T T ℂ)))
      {s : ℂ | B₀ + s • H ∈ logSeriesDomain U a q} := differentiableOn_const _
  exact hconst.sub htsum

theorem exists_logSeriesDomain {B₁ : Matrix T T ℂ} (hB : B₁.PosDef) :
    ∃ (U : Matrix T T ℂ) (a q : ℝ), star U * U = 1 ∧ U * star U = 1 ∧ 0 < a ∧ 0 ≤ q ∧
      q < 1 ∧ B₁ ∈ logSeriesDomain U a q := by
  have hH := hB.isHermitian
  have h1 := star_eigenvectorMatrix_mul hH
  have h2 := eigenvectorMatrix_mul_star hH
  have h3 := star_eigenvectorMatrix_mul_mul hH
  generalize eigenvectorMatrix hH = U at h1 h2 h3
  have hpos : ∀ j, 0 < hH.eigenvalues j := hB.eigenvalues_pos
  set a : ℝ := (1 + ∑ j, hH.eigenvalues j)⁻¹ with ha_def
  have hsum : 0 ≤ ∑ j, hH.eigenvalues j := Finset.sum_nonneg fun j _ => (hpos j).le
  have ha : 0 < a := inv_pos.2 (by linarith)
  have hal : ∀ j, 0 < a * hH.eigenvalues j ∧ a * hH.eigenvalues j < 1 := by
    intro j
    refine ⟨mul_pos ha (hpos j), ?_⟩
    have hle : hH.eigenvalues j ≤ ∑ k, hH.eigenvalues k :=
      Finset.single_le_sum (fun k _ => (hpos k).le) (Finset.mem_univ j)
    rw [ha_def, inv_mul_lt_iff₀ (by linarith)]
    linarith
  have hN : star U * (1 - (a : ℂ) • B₁) * U =
      diagonal fun j => ((1 - a * hH.eigenvalues j : ℝ) : ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.smul_mul, h3]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hn : ‖star U * (1 - (a : ℂ) • B₁) * U‖ < 1 := by
    rw [hN, linfty_opNorm_diagonal, pi_norm_lt_iff one_pos]
    intro j
    rw [Complex.norm_of_nonneg (by linarith [(hal j).2])]
    linarith [(hal j).1]
  refine ⟨U, a, (‖star U * (1 - (a : ℂ) • B₁) * U‖ + 1) / 2, h1, h2, ha,
    by positivity, by linarith, ?_⟩
  show ‖star U * (1 - (a : ℂ) • B₁) * U‖ < _
  linarith

theorem abs_one_sub_lt_of_mem_logSeriesDomain {U : Matrix T T ℂ} (h2 : U * star U = 1)
    {a q : ℝ} (hq : q ≤ 1) {B : Matrix T T ℂ} (hB : B.IsHermitian)
    (hBD : B ∈ logSeriesDomain U a q) (j : T) : |1 - a * hB.eigenvalues j| < 1 := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hB
  have hej : B *ᵥ ⇑(hB.eigenvectorBasis j) =
      (hB.eigenvalues j : ℂ) • ⇑(hB.eigenvectorBasis j) := he.eigen j
  have horth : star ⇑(hB.eigenvectorBasis j) ⬝ᵥ ⇑(hB.eigenvectorBasis j) = 1 := by
    have h := he.orth j j
    rw [ite_eq_left rfl] at h
    exact h
  generalize ⇑(hB.eigenvectorBasis j) = e at hej horth
  have hNq : ‖star U * (1 - (a : ℂ) • B) * U‖ < q := hBD
  have hUw : U *ᵥ (star U *ᵥ e) = e := by rw [mulVec_mulVec, h2, one_mulVec]
  have hNw : (star U * (1 - (a : ℂ) • B) * U) *ᵥ (star U *ᵥ e) =
      (((1 - a * hB.eigenvalues j) : ℝ) : ℂ) • (star U *ᵥ e) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hUw, sub_smul_mulVec_of_eigen hej, mulVec_smul]
  have hw : star U *ᵥ e ≠ 0 := by
    intro hw0
    have h0 : e = 0 := by rw [← hUw, hw0, mulVec_zero]
    rw [h0, dotProduct_zero] at horth
    exact zero_ne_one horth
  have hwpos : 0 < ‖star U *ᵥ e‖ := norm_pos_iff.2 hw
  have h3 := linfty_opNorm_mulVec (star U * (1 - (a : ℂ) • B) * U) (star U *ᵥ e)
  rw [hNw, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 : |1 - a * hB.eigenvalues j| ≤ ‖star U * (1 - (a : ℂ) • B) * U‖ :=
    le_of_mul_le_mul_right h3 hwpos
  linarith

theorem matrixLog_eq_logSeries_of_mem {U : Matrix T T ℂ} (h2 : U * star U = 1) {a q : ℝ}
    (ha : 0 < a) (hq : q ≤ 1) {B : Matrix T T ℂ} (hB : B.IsHermitian)
    (hBD : B ∈ logSeriesDomain U a q) : matrixLog B = logSeries a B :=
  matrixLog_eq_logSeries hB ha fun j => abs_one_sub_lt_of_mem_logSeriesDomain h2 hq hB hBD j

end Norm

end

end B0110
