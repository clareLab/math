module

public import B0077.Statements.Main
public import B0077.Spectral.Interpolation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace B0077

open Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius

theorem star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' z

section Frobenius

variable {κ μ : Type*} [Fintype κ] [Fintype μ]

theorem frobeniusNorm_eq_norm (M : Matrix κ μ ℂ) : frobeniusNorm M = ‖M‖ := by
  rw [frobeniusNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

theorem frobeniusNorm_nonneg (M : Matrix κ μ ℂ) : 0 ≤ frobeniusNorm M := Real.sqrt_nonneg _

theorem frobeniusNorm_sq (M : Matrix κ μ ℂ) :
    frobeniusNorm M ^ 2 = ∑ x, ∑ y, ‖M x y‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem frobeniusNorm_sub_le (X Y Z : Matrix κ μ ℂ) :
    frobeniusNorm (X - Z) ≤ frobeniusNorm (X - Y) + frobeniusNorm (Y - Z) := by
  simp only [frobeniusNorm_eq_norm]
  exact norm_sub_le_norm_sub_add_norm_sub X Y Z

theorem frobeniusNorm_add_le (X Y : Matrix κ μ ℂ) :
    frobeniusNorm (X + Y) ≤ frobeniusNorm X + frobeniusNorm Y := by
  simp only [frobeniusNorm_eq_norm]
  exact norm_add_le X Y

theorem frobeniusNorm_sub_comm (X Y : Matrix κ μ ℂ) :
    frobeniusNorm (X - Y) = frobeniusNorm (Y - X) := by
  simp only [frobeniusNorm_eq_norm]
  exact norm_sub_rev X Y

theorem frobeniusNorm_conjTranspose (M : Matrix κ μ ℂ) : frobeniusNorm Mᴴ = frobeniusNorm M := by
  rw [frobeniusNorm, frobeniusNorm, Finset.sum_comm]
  simp

theorem frobeniusNorm_sq_eq_re_trace (M : Matrix κ μ ℂ) :
    frobeniusNorm M ^ 2 = (Mᴴ * M).trace.re := by
  rw [frobeniusNorm_sq, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul_self_eq, Complex.ofReal_re]

theorem norm_trace_mul_le (Y : Matrix κ μ ℂ) (Z : Matrix μ κ ℂ) :
    ‖(Y * Z).trace‖ ≤ frobeniusNorm Y * frobeniusNorm Z := by
  have h1 : ‖(Y * Z).trace‖ ≤ ∑ i, ∑ j, ‖Y i j‖ * ‖Z j i‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
  have h2 : (∑ i, ∑ j, ‖Y i j‖ * ‖Z j i‖) ^ 2 ≤
      (∑ i, ∑ j, ‖Y i j‖ ^ 2) * ∑ i, ∑ j, ‖Z j i‖ ^ 2 := by
    simp only [← Fintype.sum_prod_type']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ i, ∑ j, ‖Z j i‖ ^ 2 = ∑ j, ∑ i, ‖Z j i‖ ^ 2 := Finset.sum_comm
  rw [frobeniusNorm, frobeniusNorm, ← Real.sqrt_mul
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), ← h3]
  exact h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))

end Frobenius

section Contraction

variable {κ μ : Type*} [Fintype κ] [Fintype μ]

def IsContraction (K : Matrix κ κ ℂ) : Prop :=
  ∀ v : κ → ℂ, euclideanNorm (K *ᵥ v) ≤ euclideanNorm v ∧ euclideanNorm (Kᴴ *ᵥ v) ≤ euclideanNorm v

theorem frobeniusNorm_mul_le_of_norm_mulVec_le (K : Matrix κ κ ℂ)
    (hK : ∀ v : κ → ℂ, euclideanNorm (K *ᵥ v) ≤ euclideanNorm v) (Z : Matrix κ μ ℂ) :
    frobeniusNorm (K * Z) ≤ frobeniusNorm Z := by
  rw [frobeniusNorm, frobeniusNorm]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => ‖Z x y‖ ^ 2)]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := hK (fun i => Z i j)
  rw [euclideanNorm, euclideanNorm, Real.sqrt_le_sqrt_iff
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

theorem IsContraction.frobeniusNorm_mul_le {K : Matrix κ κ ℂ} (hK : IsContraction K)
    (Z : Matrix κ μ ℂ) : frobeniusNorm (K * Z) ≤ frobeniusNorm Z :=
  frobeniusNorm_mul_le_of_norm_mulVec_le K (fun v => (hK v).1) Z

theorem IsContraction.frobeniusNorm_mul_le' {K : Matrix κ κ ℂ} (hK : IsContraction K)
    (Z : Matrix μ κ ℂ) : frobeniusNorm (Z * K) ≤ frobeniusNorm Z := by
  rw [← frobeniusNorm_conjTranspose, conjTranspose_mul, ← frobeniusNorm_conjTranspose Z]
  exact frobeniusNorm_mul_le_of_norm_mulVec_le Kᴴ (fun v => (hK v).2) Zᴴ

end Contraction

section Overlap

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem sum_norm_sq_of_conjTranspose_mul_eq_one {W : Matrix n n ℂ} (h : Wᴴ * W = 1) (l : n) :
    ∑ j, ‖W j l‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun h l) l
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h1
  have h2 : (∑ j, ((‖W j l‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_pow]
    exact (Complex.conj_mul' _).symm
  exact_mod_cast h2

noncomputable def eigenOverlap {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (j l : n) : ℝ :=
  ‖((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hσ.eigenvectorUnitary : Matrix n n ℂ)) j l‖ ^ 2

variable {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)

theorem eigenOverlap_nonneg (j l : n) : 0 ≤ eigenOverlap hρ hσ j l := sq_nonneg _

theorem sum_eigenOverlap_left (l : n) : ∑ j, eigenOverlap hρ hσ j l = 1 := by
  apply sum_norm_sq_of_conjTranspose_mul_eq_one
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (hρ.eigenvectorUnitary : Matrix n n ℂ),
    eigenvectorUnitary_mul_conjTranspose, Matrix.one_mul, eigenvectorUnitary_conjTranspose_mul]

theorem sum_eigenOverlap_right (j : n) : ∑ l, eigenOverlap hρ hσ j l = 1 := by
  have h := sum_norm_sq_of_conjTranspose_mul_eq_one (W :=
    ((hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hσ.eigenvectorUnitary : Matrix n n ℂ))ᴴ) (by
      rw [conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc (hσ.eigenvectorUnitary : Matrix n n ℂ),
        eigenvectorUnitary_mul_conjTranspose, Matrix.one_mul,
        eigenvectorUnitary_conjTranspose_mul]) j
  simpa [eigenOverlap] using h

theorem trace_cfc_mul_cfc (f g : ℝ → ℝ) :
    (hρ.cfc f * hσ.cfc g).trace = ∑ j, ∑ l,
      ((eigenOverlap hρ hσ j l * f (hρ.eigenvalues j) * g (hσ.eigenvalues l) : ℝ) : ℂ) := by
  rw [cfc_eq_conj, cfc_eq_conj]
  have hUU : (hρ.eigenvectorUnitary : Matrix n n ℂ) * (hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
    eigenvectorUnitary_mul_conjTranspose hρ
  have hUU' : (hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hρ.eigenvectorUnitary : Matrix n n ℂ) =
      1 :=
    eigenvectorUnitary_conjTranspose_mul hρ
  set U := (hρ.eigenvectorUnitary : Matrix n n ℂ)
  set V := (hσ.eigenvectorUnitary : Matrix n n ℂ)
  set Df := diagonal (fun k => (f (hρ.eigenvalues k) : ℂ))
  set Dg := diagonal (fun k => (g (hσ.eigenvalues k) : ℂ))
  have h : U * Df * Uᴴ * (V * Dg * Vᴴ) = U * (Df * (Uᴴ * V) * Dg * (Uᴴ * V)ᴴ) * Uᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc U * Df * Uᴴ * (V * Dg * Vᴴ) = U * Df * Uᴴ * V * Dg * Vᴴ * (U * Uᴴ) := by
          rw [hUU]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h, trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_diagonal, diagonal_mul, conjTranspose_apply, eigenOverlap]
  have hc := star_mul_self_eq ((Uᴴ * V) j l)
  push_cast at hc ⊢
  rw [← hc]
  ring

theorem cfc_conj_apply (f : ℝ → ℝ) (l : n) :
    ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hρ.cfc f *
      (hσ.eigenvectorUnitary : Matrix n n ℂ)) l l =
      ∑ j, ((eigenOverlap hρ hσ j l * f (hρ.eigenvalues j) : ℝ) : ℂ) := by
  rw [cfc_eq_conj]
  set U := (hρ.eigenvectorUnitary : Matrix n n ℂ)
  set V := (hσ.eigenvectorUnitary : Matrix n n ℂ)
  set Df := diagonal (fun k => (f (hρ.eigenvalues k) : ℂ))
  have h : Vᴴ * (U * Df * Uᴴ) * V = (Uᴴ * V)ᴴ * Df * (Uᴴ * V) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, conjTranspose_apply, eigenOverlap]
  have hc := star_mul_self_eq ((Uᴴ * V) j l)
  push_cast at hc ⊢
  rw [← hc]
  ring

theorem conj_self_apply (l : n) :
    ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * σ * (hσ.eigenvectorUnitary : Matrix n n ℂ)) l l =
      (hσ.eigenvalues l : ℂ) := by
  have hVV : (hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hσ.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    eigenvectorUnitary_conjTranspose_mul hσ
  calc ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * σ *
        (hσ.eigenvectorUnitary : Matrix n n ℂ)) l l
      = ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hσ.cfc (fun x => x) *
        (hσ.eigenvectorUnitary : Matrix n n ℂ)) l l := by rw [cfc_id_eq hσ]
    _ = ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hσ.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun k => (hσ.eigenvalues k : ℂ)) *
        ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix n n ℂ))) l l := by
        rw [cfc_eq_conj]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hVV, Matrix.one_mul, Matrix.mul_one, diagonal_apply_eq]

end Overlap

section Divergence

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

noncomputable def relativeEntropy (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  ∑ j, ∑ l, eigenOverlap hρ hσ j l * hρ.eigenvalues j *
    (Real.log (hρ.eigenvalues j) - Real.log (hσ.eigenvalues l))

noncomputable def affinity (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  ∑ j, ∑ l, eigenOverlap hρ hσ j l * Real.sqrt (hρ.eigenvalues j) * Real.sqrt (hσ.eigenvalues l)

noncomputable def hellingerDistance (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  frobeniusNorm (hρ.cfc Real.sqrt - hσ.cfc Real.sqrt)

theorem conj_apply_eq_sum (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (l : n) :
    ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * ρ * (hσ.eigenvectorUnitary : Matrix n n ℂ)) l l =
      ∑ j, ((eigenOverlap hρ hσ j l * hρ.eigenvalues j : ℝ) : ℂ) := by
  calc ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * ρ *
        (hσ.eigenvectorUnitary : Matrix n n ℂ)) l l
      = ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hρ.cfc (fun x => x) *
        (hσ.eigenvectorUnitary : Matrix n n ℂ)) l l := by rw [cfc_id_eq hρ]
    _ = _ := cfc_conj_apply hρ hσ _ l

theorem re_trace_eq_sum_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ k, hA.eigenvalues k := by
  have h := sum_eigenvalues_eq_re_trace hA (fun x => x)
  rw [cfc_id_eq hA] at h
  exact h.symm

theorem two_mul_sub_le_mul_log_sub (c μ ν : ℝ) (hc : 0 ≤ c) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hs : ν = 0 → c * μ = 0) :
    2 * (c * μ) - 2 * (c * Real.sqrt μ * Real.sqrt ν) ≤
      c * μ * (Real.log μ - Real.log ν) := by
  rcases hμ.eq_or_lt with h | h
  · subst h
    simp
  rcases hν.eq_or_lt with h' | h'
  · have hc0 : c = 0 := by
      have := hs h'.symm
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exact absurd h0 h.ne'
    subst hc0
    simp
  have ha : 0 < Real.sqrt μ := Real.sqrt_pos.mpr h
  have hb : 0 < Real.sqrt ν := Real.sqrt_pos.mpr h'
  have hlog : Real.log (Real.sqrt ν / Real.sqrt μ) ≤ Real.sqrt ν / Real.sqrt μ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hμ' : Real.log μ = 2 * Real.log (Real.sqrt μ) := by
    rw [← Real.log_rpow ha, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt h.le]
  have hν' : Real.log ν = 2 * Real.log (Real.sqrt ν) := by
    rw [← Real.log_rpow hb, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt h'.le]
  have hkey : 2 * (1 - Real.sqrt ν / Real.sqrt μ) ≤ Real.log μ - Real.log ν := by
    rw [hμ', hν']
    linarith
  have hcμ : 0 ≤ c * μ := mul_nonneg hc h.le
  calc 2 * (c * μ) - 2 * (c * Real.sqrt μ * Real.sqrt ν)
      = c * μ * (2 * (1 - Real.sqrt ν / Real.sqrt μ)) := by
        have hd : μ / Real.sqrt μ = Real.sqrt μ := Real.div_sqrt
        calc 2 * (c * μ) - 2 * (c * Real.sqrt μ * Real.sqrt ν)
            = 2 * (c * μ) - 2 * c * (μ / Real.sqrt μ) * Real.sqrt ν := by rw [hd]; ring
          _ = c * μ * (2 * (1 - Real.sqrt ν / Real.sqrt μ)) := by ring
    _ ≤ c * μ * (Real.log μ - Real.log ν) := mul_le_mul_of_nonneg_left hkey hcμ

theorem relativeEntropy_ge (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (htr : ∑ j, hρ.1.eigenvalues j = 1)
    (hs : ∀ j l, hσ.1.eigenvalues l = 0 → eigenOverlap hρ.1 hσ.1 j l * hρ.1.eigenvalues j = 0) :
    2 - 2 * affinity hρ.1 hσ.1 ≤ relativeEntropy hρ.1 hσ.1 := by
  have h1 : ∑ j, ∑ l, eigenOverlap hρ.1 hσ.1 j l * hρ.1.eigenvalues j = 1 := by
    rw [← htr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, sum_eigenOverlap_right, one_mul]
  have h2 : 2 - 2 * affinity hρ.1 hσ.1 = ∑ j, ∑ l, (2 * (eigenOverlap hρ.1 hσ.1 j l *
      hρ.1.eigenvalues j) - 2 * (eigenOverlap hρ.1 hσ.1 j l * Real.sqrt (hρ.1.eigenvalues j) *
        Real.sqrt (hσ.1.eigenvalues l))) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, affinity]
    ring
  rw [h2, relativeEntropy]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
    two_mul_sub_le_mul_log_sub _ _ _ (eigenOverlap_nonneg _ _ j l) (hρ.eigenvalues_nonneg j)
      (hσ.eigenvalues_nonneg l) (hs j l)

theorem cfc_sqrt_mul_self (hρ : ρ.PosSemidef) : hρ.1.cfc Real.sqrt * hρ.1.cfc Real.sqrt = ρ := by
  rw [cfc_mul_cfc]
  conv_rhs => rw [← cfc_id_eq hρ.1]
  exact cfc_congr_eigenvalues hρ.1 fun k => Real.mul_self_sqrt (hρ.eigenvalues_nonneg k)

theorem hellingerDistance_sq (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    hellingerDistance hρ.1 hσ.1 ^ 2 = ∑ j, hρ.1.eigenvalues j + ∑ l, hσ.1.eigenvalues l -
      2 * affinity hρ.1 hσ.1 := by
  have hX : (hρ.1.cfc Real.sqrt - hσ.1.cfc Real.sqrt)ᴴ =
      hρ.1.cfc Real.sqrt - hσ.1.cfc Real.sqrt := by
    rw [conjTranspose_sub, IsHermitian.isHermitian_cfc, IsHermitian.isHermitian_cfc]
  rw [hellingerDistance, frobeniusNorm_sq_eq_re_trace, hX]
  have e : (hρ.1.cfc Real.sqrt - hσ.1.cfc Real.sqrt) * (hρ.1.cfc Real.sqrt - hσ.1.cfc Real.sqrt) =
      hρ.1.cfc Real.sqrt * hρ.1.cfc Real.sqrt - hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt -
        hσ.1.cfc Real.sqrt * hρ.1.cfc Real.sqrt + hσ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt := by
    noncomm_ring
  rw [e, cfc_sqrt_mul_self hρ, cfc_sqrt_mul_self hσ, trace_add, trace_sub, trace_sub,
    trace_mul_comm (hσ.1.cfc Real.sqrt), trace_cfc_mul_cfc]
  simp only [Complex.add_re, Complex.sub_re, re_trace_eq_sum_eigenvalues hρ.1,
    re_trace_eq_sum_eigenvalues hσ.1, Complex.re_sum, Complex.ofReal_re, affinity]
  ring

theorem two_sub_two_mul_affinity (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ∑ j, hρ.1.eigenvalues j = 1) (hσ1 : ∑ l, hσ.1.eigenvalues l = 1) :
    hellingerDistance hρ.1 hσ.1 ^ 2 = 2 - 2 * affinity hρ.1 hσ.1 := by
  rw [hellingerDistance_sq hρ hσ, hρ1, hσ1]
  ring

theorem frobeniusNorm_cfc_sqrt_sq (hρ : ρ.PosSemidef) :
    frobeniusNorm (hρ.1.cfc Real.sqrt) ^ 2 = ∑ j, hρ.1.eigenvalues j := by
  rw [frobeniusNorm_sq_eq_re_trace, IsHermitian.isHermitian_cfc, cfc_sqrt_mul_self hρ,
    re_trace_eq_sum_eigenvalues hρ.1]

theorem hellingerDistance_triangle {τ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hτ : τ.IsHermitian) :
    hellingerDistance hρ hτ ≤ hellingerDistance hρ hσ + hellingerDistance hσ hτ :=
  frobeniusNorm_sub_le _ _ _

theorem hellingerDistance_comm (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    hellingerDistance hρ hσ = hellingerDistance hσ hρ :=
  frobeniusNorm_sub_comm _ _

theorem mul_sq_add_mul_sq_ge (a b y₁ y₂ : ℝ) (hab : a + b = 1) :
    a * b * (y₁ + y₂) ^ 2 ≤ a * y₁ ^ 2 + b * y₂ ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  nlinarith [sq_nonneg (a * y₁ - (1 - a) * y₂)]

theorem norm_trace_contraction_mul_sub_le {K : Matrix n n ℂ} (hK : IsContraction K)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ∑ j, hρ.1.eigenvalues j = 1)
    (hσ1 : ∑ l, hσ.1.eigenvalues l = 1) :
    ‖(K * (ρ - σ)).trace‖ ≤ 2 * hellingerDistance hρ.1 hσ.1 := by
  set a := hρ.1.cfc Real.sqrt
  set b := hσ.1.cfc Real.sqrt
  have ha : frobeniusNorm a = 1 := by
    have h := frobeniusNorm_cfc_sqrt_sq hρ
    rw [hρ1] at h
    nlinarith [frobeniusNorm_nonneg a]
  have hb : frobeniusNorm b = 1 := by
    have h := frobeniusNorm_cfc_sqrt_sq hσ
    rw [hσ1] at h
    nlinarith [frobeniusNorm_nonneg b]
  have hab : frobeniusNorm (a + b) ≤ 2 := by
    have := frobeniusNorm_add_le a b
    linarith
  have hH : hellingerDistance hρ.1 hσ.1 = frobeniusNorm (a - b) := rfl
  have hρ' : ρ = a * a := (cfc_sqrt_mul_self hρ).symm
  have hσ' : σ = b * b := (cfc_sqrt_mul_self hσ).symm
  have hsum : (a - b) * (a + b) + (a + b) * (a - b) = (2 : ℂ) • (a * a - b * b) := by
    rw [two_smul]
    noncomm_ring
  have e : K * (ρ - σ) = (1 / 2 : ℂ) • (K * (a - b) * (a + b)) +
      (1 / 2 : ℂ) • (K * (a + b) * (a - b)) := by
    rw [hρ', hσ', ← smul_add, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hsum,
      Matrix.mul_smul, smul_smul]
    norm_num
  have h1 : ‖(K * (a - b) * (a + b)).trace‖ ≤ 2 * frobeniusNorm (a - b) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc]
    exact (norm_trace_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hK.frobeniusNorm_mul_le' (a + b)).trans hab) (frobeniusNorm_nonneg _))
  have h2 : ‖(K * (a + b) * (a - b)).trace‖ ≤ 2 * frobeniusNorm (a - b) :=
    (norm_trace_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hK.frobeniusNorm_mul_le (a + b)).trans hab) (frobeniusNorm_nonneg _))
  rw [e, trace_add, trace_smul, trace_smul, hH]
  set t₁ := (K * (a - b) * (a + b)).trace
  set t₂ := (K * (a + b) * (a - b)).trace
  calc ‖(1 / 2 : ℂ) • t₁ + (1 / 2 : ℂ) • t₂‖
      ≤ ‖(1 / 2 : ℂ) • t₁‖ + ‖(1 / 2 : ℂ) • t₂‖ := norm_add_le _ _
    _ = (1 / 2) * ‖t₁‖ + (1 / 2) * ‖t₂‖ := by
        rw [norm_smul, norm_smul]
        norm_num
    _ ≤ 2 * frobeniusNorm (a - b) := by linarith

end Divergence

end B0077
