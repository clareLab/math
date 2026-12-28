module

public import B0173.Matrix.EigenvalueCount
public import B0173.Matrix.SignedHalving
public import B0173.Qubit.SiteOperatorAlgebra

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

theorem re_dotProduct_nonneg {m : Type} [Fintype m] {X : Matrix m m ℂ} (hX : X.PosSemidef)
    (u : m → ℂ) : 0 ≤ (star u ⬝ᵥ (X *ᵥ u)).re := by
  have h := hX.dotProduct_mulVec_nonneg u
  rw [Complex.le_def] at h
  simpa using h.1

theorem re_star_dotProduct_self {m : Type} [Fintype m] (u : m → ℂ) :
    (star u ⬝ᵥ u).re = ∑ c, Complex.normSq (u c) := by
  rw [dotProduct, Complex.re_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem eq_zero_of_re_le {m : Type} [Fintype m] {u : m → ℂ} (h : (star u ⬝ᵥ u).re ≤ 0) :
    u = 0 := by
  rw [re_star_dotProduct_self] at h
  funext c
  have h1 := (sum_eq_zero_iff_of_nonneg fun c _ => Complex.normSq_nonneg (u c)).1
    (le_antisymm h (sum_nonneg fun c _ => Complex.normSq_nonneg (u c))) c (mem_univ c)
  exact Complex.normSq_eq_zero.1 h1

theorem dotProduct_mulVec_spectralFunction {A : Matrix m m ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (v : m → ℂ) :
    star v ⬝ᵥ (spectralFunction hA f *ᵥ v) =
      ((∑ k, f (hA.eigenvalues k) * ‖eigenCoefficients hA v k‖ ^ 2 : ℝ) : ℂ) := by
  rw [spectralFunction, dotProduct_mulVec_conjTranspose_conj]
  exact star_dotProduct_diagonal _ _

theorem spectralFunction_add {A : Matrix m m ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    spectralFunction hA f + spectralFunction hA g =
      spectralFunction hA (fun x => f x + g x) := by
  simp only [spectralFunction]
  have e : diagonal (fun k => ((f (hA.eigenvalues k) + g (hA.eigenvalues k) : ℝ) : ℂ)) =
      diagonal (fun k => ((f (hA.eigenvalues k) : ℝ) : ℂ)) +
        diagonal (fun k => ((g (hA.eigenvalues k) : ℝ) : ℂ)) := by
    rw [diagonal_add]
    congr 1
    funext k
    rw [Complex.ofReal_add]
  rw [e, mul_add, add_mul]

theorem spectralFunction_sum {A : Matrix m m ℂ} (hA : A.IsHermitian) {ι : Type} (s : Finset ι)
    (f : ι → ℝ → ℝ) :
    ∑ j ∈ s, spectralFunction hA (f j) = spectralFunction hA (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rw [show (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) from rfl, spectralFunction_const]
    simp
  | insert a s ha ih =>
    rw [sum_insert ha, ih, spectralFunction_add]
    congr 1
    funext x
    rw [sum_insert ha]

theorem spectralFunction_smul {A : Matrix m m ℂ} (hA : A.IsHermitian) (r : ℝ) (f : ℝ → ℝ) :
    (r : ℂ) • spectralFunction hA f = spectralFunction hA (fun x => r * f x) := by
  simp only [spectralFunction]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  split_ifs
  · push_cast
    ring
  · rw [mul_zero]

theorem posSemidef_spectralFunction_sub {A : Matrix m m ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ k, f (hA.eigenvalues k) ≤ g (hA.eigenvalues k)) :
    (spectralFunction hA g - spectralFunction hA f).PosSemidef := by
  rw [spectralFunction_sub]
  exact posSemidef_spectralFunction hA fun k => sub_nonneg.2 (h k)

theorem posSemidef_smul_one_sub_mul_conjTranspose {Y : Matrix m m ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ((κ : ℂ) • (1 : Matrix m m ℂ) - Yᴴ * Y).PosSemidef) :
    ((κ : ℂ) • (1 : Matrix m m ℂ) - Y * Yᴴ).PosSemidef := by
  have hG : (Y * Yᴴ).IsHermitian := isHermitian_mul_conjTranspose_self Y
  refine posSemidef_smul_one_sub hG fun k => ?_
  set v : m → ℂ := ⇑(hG.eigenvectorBasis k)
  set μ := hG.eigenvalues k
  have hv1 : star v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self hG k
  have hGv : (Y * Yᴴ) *ᵥ v = (μ : ℂ) • v := by
    rw [hG.mulVec_eigenvectorBasis k, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  set w := Yᴴ *ᵥ v
  have hww : star w ⬝ᵥ w = (μ : ℂ) := by
    rw [star_mulVec, ← dotProduct_mulVec, conjTranspose_conjTranspose, mulVec_mulVec, hGv,
      dotProduct_smul, hv1, smul_eq_mul, mul_one]
  have hYw : (Yᴴ * Y) *ᵥ w = (μ : ℂ) • w := by
    rw [← mulVec_mulVec, mulVec_mulVec (M := Y) (N := Yᴴ), hGv, mulVec_smul]
  have hq := h.dotProduct_mulVec_nonneg w
  rw [sub_mulVec, smul_mulVec, one_mulVec, hYw, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    hww, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.zero_le_real] at hq
  have hμ : 0 ≤ μ := (posSemidef_self_mul_conjTranspose Y).eigenvalues_nonneg k
  by_contra hlt
  push Not at hlt
  nlinarith

theorem posSemidef_smul_sub_mul_mul {A R : Matrix m m ℂ} (hA : A.PosSemidef) (hR : Rᴴ = R)
    (hRR : R * R = R) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ((κ : ℂ) • (1 : Matrix m m ℂ) - R * A * R).PosSemidef) :
    ((κ : ℂ) • A - A * R * A).PosSemidef := by
  obtain ⟨B, hB⟩ := exists_eq_conjTranspose_mul_self hA
  have h1 : (B * R)ᴴ * (B * R) = R * A * R := by
    rw [conjTranspose_mul, hR, hB]
    simp only [Matrix.mul_assoc]
  rw [← h1] at h
  have h2 := posSemidef_smul_one_sub_mul_conjTranspose hκ h
  have h3 : B * R * (B * R)ᴴ = B * R * Bᴴ := by
    rw [conjTranspose_mul, hR]
    calc B * R * (R * Bᴴ) = B * (R * R) * Bᴴ := by simp only [Matrix.mul_assoc]
      _ = B * R * Bᴴ := by rw [hRR]
  rw [h3] at h2
  have h4 := h2.conjTranspose_mul_mul_same B
  have e : Bᴴ * ((κ : ℂ) • (1 : Matrix m m ℂ) - B * R * Bᴴ) * B = (κ : ℂ) • A - A * R * A := by
    rw [hB, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc]
    congr 1
    simp only [Matrix.mul_assoc]
  rwa [e] at h4

theorem posSemidef_three_mul_sub (a b c : Matrix m m ℂ) :
    ((aᴴ * a + bᴴ * b + cᴴ * c) + (aᴴ * a + bᴴ * b + cᴴ * c) + (aᴴ * a + bᴴ * b + cᴴ * c) -
      (a + b + c)ᴴ * (a + b + c)).PosSemidef := by
  have e : (aᴴ * a + bᴴ * b + cᴴ * c) + (aᴴ * a + bᴴ * b + cᴴ * c) +
      (aᴴ * a + bᴴ * b + cᴴ * c) - (a + b + c)ᴴ * (a + b + c) =
      (a - b)ᴴ * (a - b) + (b - c)ᴴ * (b - c) + (a - c)ᴴ * (a - c) := by
    simp only [conjTranspose_add, conjTranspose_sub]
    noncomm_ring
  rw [e]
  exact ((posSemidef_conjTranspose_mul_self _).add (posSemidef_conjTranspose_mul_self _)).add
    (posSemidef_conjTranspose_mul_self _)

omit [DecidableEq m] in
theorem re_trace_le_of_posSemidef_sub {X Y : Matrix m m ℂ} (h : (Y - X).PosSemidef) :
    (trace X).re ≤ (trace Y).re := by
  have h1 := h.trace_nonneg
  rw [trace_sub, Complex.le_def] at h1
  simp only [Complex.zero_re, Complex.sub_re] at h1
  linarith [h1.1]

theorem re_trace_pow_succ_le {V : Matrix m m ℂ} (hV : V.PosSemidef) {ξ : ℝ} (_hξ : 0 ≤ ξ)
    (h : ((ξ : ℂ) • (1 : Matrix m m ℂ) - V).PosSemidef) (p : ℕ) :
    (trace (V ^ (p + 1))).re ≤ ξ ^ p * (trace V).re := by
  have h1 := trace_pow_re hV.1 (p + 1)
  have h2 := trace_pow_re hV.1 1
  rw [pow_one] at h2
  rw [h1, h2, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hk0 := hV.eigenvalues_nonneg k
  have hk1 := eigenvalues_le_of_posSemidef_smul_one_sub hV.1 h k
  rw [pow_one, pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk0 hk1 p) hk0

end

end B0173
