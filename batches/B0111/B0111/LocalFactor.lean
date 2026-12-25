module

public import B0111.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

noncomputable section

namespace B0111

open Complex Finset

def eigenvaluesOfPair (p : ℂ × ℂ) : Fin 4 → ℂ := ![p.1, I * p.1, p.2, I * p.2]

def powerSum (p : ℂ × ℂ) (k : ℕ) : ℂ := ∑ j, eigenvaluesOfPair p j ^ k

theorem powerSum_eq (p : ℂ × ℂ) (k : ℕ) :
    powerSum p k = (1 + I ^ k) * (p.1 ^ k + p.2 ^ k) := by
  simp only [powerSum, eigenvaluesOfPair, Fin.sum_univ_four]
  simp [mul_pow]
  ring

theorem norm_eigenvaluesOfPair {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1) (j : Fin 4) :
    ‖eigenvaluesOfPair p j‖ = 1 := by
  fin_cases j <;> simp [eigenvaluesOfPair, h1, h2]

theorem norm_powerSum_le {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1) (k : ℕ) :
    ‖powerSum p k‖ ≤ 4 := by
  calc ‖powerSum p k‖ ≤ ∑ j, ‖eigenvaluesOfPair p j ^ k‖ := norm_sum_le _ _
    _ = 4 := by simp [norm_pow, norm_eigenvaluesOfPair h1 h2]

theorem powerSum_two (p : ℂ × ℂ) : powerSum p 2 = 0 := by
  rw [powerSum_eq]
  simp

theorem powerSum_one (p : ℂ × ℂ) : powerSum p 1 = (1 + I) * (p.1 + p.2) := by
  rw [powerSum_eq]
  simp

def unimodularPair (t : ℂ) : ℂ × ℂ :=
  (exp (((arg (t / (1 + I)) + Real.arccos (‖t / (1 + I)‖ / 2) : ℝ) : ℂ) * I),
    exp (((arg (t / (1 + I)) - Real.arccos (‖t / (1 + I)‖ / 2) : ℝ) : ℂ) * I))

theorem norm_unimodularPair_fst (t : ℂ) : ‖(unimodularPair t).1‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem norm_unimodularPair_snd (t : ℂ) : ‖(unimodularPair t).2‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem norm_one_add_I : ‖(1 + I : ℂ)‖ = Real.sqrt 2 := by
  have h : ‖(1 + I : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm]
    have : (1 + I : ℂ) = ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I := by simp
    rw [this, normSq_add_mul_I]
    norm_num
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem one_add_I_mul_unimodularPair {t : ℂ} (ht : ‖t‖ ≤ 2 * Real.sqrt 2) :
    (1 + I) * ((unimodularPair t).1 + (unimodularPair t).2) = t := by
  set w := t / (1 + I) with hw
  have hI : (1 + I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hwn : ‖w‖ ≤ 2 := by
    rw [hw, norm_div, norm_one_add_I, div_le_iff₀ hs]
    linarith
  have hc : Real.cos (Real.arccos (‖w‖ / 2)) = ‖w‖ / 2 :=
    Real.cos_arccos (by linarith [norm_nonneg w]) (by linarith)
  set θ := Real.arccos (‖w‖ / 2)
  have hsum : (unimodularPair t).1 + (unimodularPair t).2 = w := by
    have e1 : (unimodularPair t).1 = exp (arg w * I) * exp (θ * I) := by
      simp only [unimodularPair, ← hw]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 : (unimodularPair t).2 = exp (arg w * I) * exp (-θ * I) := by
      simp only [unimodularPair, ← hw]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e3 : exp (θ * I) + exp (-θ * I) = 2 * (Real.cos θ : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos]
      ring
    rw [e1, e2, ← mul_add, e3, hc]
    have := norm_mul_exp_arg_mul_I w
    push_cast
    linear_combination this
  rw [hsum, hw]
  field_simp

theorem localFactor_diagonal {r : ℕ} (μ : Fin r → ℂ) (N : ℕ) (s : ℂ) :
    localFactor (Matrix.diagonal μ) N s = (∏ j, (1 - (N : ℂ) ^ (-s) * μ j))⁻¹ := by
  unfold localFactor
  have h : (1 : Matrix (Fin r) (Fin r) ℂ) - ((N : ℂ) ^ (-s)) • Matrix.diagonal μ =
      Matrix.diagonal fun j => 1 - (N : ℂ) ^ (-s) * μ j := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [h, Matrix.det_diagonal]

theorem diagonal_mem_unitaryGroup {r : ℕ} {μ : Fin r → ℂ} (h : ∀ j, ‖μ j‖ = 1) :
    Matrix.diagonal μ ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have : (fun j => μ j * star μ j) = fun _ => (1 : ℂ) := by
    funext j
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h j]
    simp
  rw [this]
  exact Matrix.diagonal_one

def logLocalFactor (p : ℂ × ℂ) (z : ℂ) : ℂ := ∑ j, -log (1 - z * eigenvaluesOfPair p j)

theorem norm_mul_eigenvaluesOfPair {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1) (z : ℂ)
    (j : Fin 4) :
    ‖z * eigenvaluesOfPair p j‖ = ‖z‖ := by
  rw [norm_mul, norm_eigenvaluesOfPair h1 h2, mul_one]

theorem one_sub_mul_eigenvaluesOfPair_ne_zero {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1) {z : ℂ}
    (hz : ‖z‖ < 1) (j : Fin 4) : 1 - z * eigenvaluesOfPair p j ≠ 0 := by
  intro h
  have : z * eigenvaluesOfPair p j = 1 := (sub_eq_zero.mp h).symm
  have h' := norm_mul_eigenvaluesOfPair h1 h2 z j
  rw [this, norm_one] at h'
  linarith

theorem exp_logLocalFactor {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1) {z : ℂ}
    (hz : ‖z‖ < 1) : exp (logLocalFactor p z) = (∏ j, (1 - z * eigenvaluesOfPair p j))⁻¹ := by
  rw [logLocalFactor, Complex.exp_sum, ← prod_inv_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Complex.exp_neg, Complex.exp_log (one_sub_mul_eigenvaluesOfPair_ne_zero h1 h2 hz j)]

theorem hasSum_logLocalFactor {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => powerSum p k * z ^ k / k) (logLocalFactor p z) := by
  have h : ∀ j ∈ (univ : Finset (Fin 4)), HasSum (fun k : ℕ => (z * eigenvaluesOfPair p j) ^ k / k)
      (-log (1 - z * eigenvaluesOfPair p j)) := fun j _ =>
    hasSum_taylorSeries_neg_log (by rw [norm_mul_eigenvaluesOfPair h1 h2]; exact hz)
  unfold logLocalFactor
  convert hasSum_sum h using 1
  funext k
  rw [powerSum, sum_mul, sum_div]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem norm_logLocalFactor_le {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) : ‖logLocalFactor p z‖ ≤ 6 * ‖z‖ := by
  calc ‖logLocalFactor p z‖ ≤ ∑ j, ‖-log (1 - z * eigenvaluesOfPair p j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, 3 / 2 * ‖z‖ := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_neg, sub_eq_add_neg]
      have hn : ‖-(z * eigenvaluesOfPair p j)‖ = ‖z‖ := by
        rw [norm_neg, norm_mul_eigenvaluesOfPair h1 h2]
      calc ‖log (1 + -(z * eigenvaluesOfPair p j))‖ ≤ 3 / 2 * ‖-(z * eigenvaluesOfPair p j)‖ :=
            norm_log_one_add_half_le_self (by rw [hn]; exact hz)
        _ = 3 / 2 * ‖z‖ := by rw [hn]
    _ = 6 * ‖z‖ := by simp; ring

theorem norm_div_natCast_le (x : ℂ) (n : ℕ) : ‖x / n‖ ≤ ‖x‖ := by
  rcases n with _ | n
  · simp
  rw [norm_div, Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos n)

theorem norm_sub_sum_range_le {c : ℕ → ℂ} {z ℓ : ℂ}
    (h : HasSum (fun k : ℕ => c k * z ^ k / k) ℓ) (hc : ∀ k, ‖c k‖ ≤ 4) (hz : ‖z‖ < 1)
    (K : ℕ) : ‖ℓ - ∑ k ∈ range K, c k * z ^ k / k‖ ≤ 4 * ‖z‖ ^ K / (1 - ‖z‖) := by
  have h' := (hasSum_nat_add_iff' K).mpr h
  have hg := (hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left (4 * ‖z‖ ^ K)
  rw [div_eq_mul_inv]
  refine h'.norm_le_of_bounded hg fun k => ?_
  calc ‖c (k + K) * z ^ (k + K) / ((k + K : ℕ) : ℂ)‖ ≤ ‖c (k + K) * z ^ (k + K)‖ :=
        norm_div_natCast_le _ _
    _ ≤ 4 * ‖z‖ ^ (k + K) := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hc _) (by positivity)
    _ = 4 * ‖z‖ ^ K * ‖z‖ ^ k := by rw [pow_add]; ring

theorem norm_sub_sum_range_two_le {c : ℕ → ℂ} {z ℓ : ℂ}
    (h : HasSum (fun k : ℕ => c k * z ^ k / k) ℓ) (hc : ∀ k, ‖c k‖ ≤ 4) (hc2 : c 2 = 0)
    (hz : ‖z‖ < 1) :
    ‖ℓ - ∑ k ∈ range 2, c k * z ^ k / k‖ ≤ 4 / 3 * ‖z‖ ^ 3 / (1 - ‖z‖) := by
  have h' := (hasSum_nat_add_iff' 3).mpr h
  have hr : ∑ k ∈ range 3, c k * z ^ k / k = ∑ k ∈ range 2, c k * z ^ k / k := by
    rw [sum_range_succ, hc2]
    simp
  rw [hr] at h'
  have hg := (hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left (4 / 3 * ‖z‖ ^ 3)
  rw [div_eq_mul_inv]
  refine h'.norm_le_of_bounded hg fun k => ?_
  have hk : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 k
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  calc ‖c (k + 3)‖ * ‖z‖ ^ (k + 3) / ((k + 3 : ℕ) : ℝ) ≤ 4 * ‖z‖ ^ (k + 3) / 3 := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hc _) (by positivity))
          (by norm_num) hk
    _ = 4 / 3 * ‖z‖ ^ 3 * ‖z‖ ^ k := by rw [pow_add]; ring

end B0111
