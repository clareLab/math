module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

namespace B0031

open Complex Matrix
open scoped ComplexOrder

noncomputable section

variable {V T₁ T₂ : Type*} [Fintype V] [DecidableEq V] [Fintype T₁] [DecidableEq T₁]
  [Fintype T₂] [DecidableEq T₂]

def margOf (e : T₁ × T₂ ≃ V) (σ : Matrix V V ℂ) : Matrix T₁ T₁ ℂ :=
  fun a a' => ∑ c, σ (e (a, c)) (e (a', c))

def tensorOf (e : T₁ × T₂ ≃ V) (x : T₁ → ℂ) (w : T₂ → ℂ) : V → ℂ :=
  fun y => x (e.symm y).1 * w (e.symm y).2

private theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' z

private theorem star_dotProduct_self {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    star u ⬝ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
  show ∑ i, star (u i) * u i = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun i _ => star_mul_self_eq_norm_sq (u i))

private theorem norm_sum_mul_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ i, a i * b i‖ ≤ Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2) :=
  calc ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i * b i‖ := norm_sum_le Finset.univ (fun i => a i * b i)
    _ = ∑ i, ‖a i‖ * ‖b i‖ := Finset.sum_congr rfl (fun i _ => norm_mul (a i) (b i))
    _ ≤ Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)

private theorem norm_sum_mul_sq_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ i, a i * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le Finset.univ (fun i => a i * b i)).trans_eq
      (Finset.sum_congr rfl (fun i _ => norm_mul (a i) (b i)))
  calc ‖∑ i, a i * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ * ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)

private theorem exists_gram_factor {ι : Type*} [Fintype ι] {σ : Matrix ι ι ℂ}
    (hσ : σ.PosSemidef) : ∃ (m : ℕ) (B : Matrix (Fin m) ι ℂ), σ = Bᴴ * B := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hσ
  refine ⟨m, Matrix.of fun k j => star (v k j), ?_⟩
  rw [hv]
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply, star_star]

private theorem dotProduct_gram {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℂ)
    (x y : ι → ℂ) : star x ⬝ᵥ ((Bᴴ * B) *ᵥ y) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

private theorem quad_gram {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℂ)
    (x : ι → ℂ) : star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = ((∑ k, ‖(B *ᵥ x) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_gram, star_dotProduct_self]

private theorem trace_gram {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℂ) :
    (Bᴴ * B).trace = ((∑ j, ∑ k, ‖B k j‖ ^ 2 : ℝ) : ℂ) := by
  show ∑ j, ∑ k, star (B k j) * B k j = ((∑ j, ∑ k, ‖B k j‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun k _ => star_mul_self_eq_norm_sq (B k j))

private def cutFactor {m : Type*} (e : T₁ × T₂ ≃ V) (B : Matrix m V ℂ) :
    Matrix (m × T₂) T₁ ℂ :=
  Matrix.of fun p a => B p.1 (e (a, p.2))

omit [Fintype V] [DecidableEq V] [Fintype T₁] [DecidableEq T₁] [DecidableEq T₂] in
private theorem margOf_gram {m : Type*} [Fintype m] (e : T₁ × T₂ ≃ V) (B : Matrix m V ℂ) :
    margOf e (Bᴴ * B) = (cutFactor e B)ᴴ * cutFactor e B := by
  ext a a'
  show ∑ c, ∑ k, star (B k (e (a, c))) * B k (e (a', c)) =
    ∑ p : m × T₂, star (B p.1 (e (a, p.2))) * B p.1 (e (a', p.2))
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq V] [DecidableEq T₁] [DecidableEq T₂] in
private theorem mulVec_tensorOf {m : Type*} (e : T₁ × T₂ ≃ V) (B : Matrix m V ℂ)
    (x : T₁ → ℂ) (w : T₂ → ℂ) (k : m) :
    (B *ᵥ tensorOf e x w) k = ∑ c, (∑ a, B k (e (a, c)) * x a) * w c :=
  calc (B *ᵥ tensorOf e x w) k = ∑ y, B k y * tensorOf e x w y := rfl
    _ = ∑ p : T₁ × T₂, B k (e p) * tensorOf e x w (e p) :=
      (Equiv.sum_comp e (fun y => B k y * tensorOf e x w y)).symm
    _ = ∑ p : T₁ × T₂, B k (e p) * (x p.1 * w p.2) := by
      simp only [tensorOf, Equiv.symm_apply_apply]
    _ = ∑ c, ∑ a, B k (e (a, c)) * (x a * w c) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    _ = ∑ c, (∑ a, B k (e (a, c)) * x a) * w c := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => (mul_assoc _ _ _).symm)

omit [DecidableEq T₁] in
private theorem bessel_row {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → T₁ → ℂ)
    (hb : ∀ J K, star (b J) ⬝ᵥ b K = if J = K then 1 else 0) (N : Matrix T₁ T₁ ℂ) (a : T₁) :
    ∑ J, ‖(N *ᵥ b J) a‖ ^ 2 ≤ ∑ a', ‖N a a'‖ ^ 2 := by
  have hv : Orthonormal ℂ (fun J => (WithLp.toLp 2 (b J) : EuclideanSpace ℂ T₁)) := by
    rw [orthonormal_iff_ite]
    intro J K
    show b K ⬝ᵥ star (b J) = if J = K then 1 else 0
    rw [dotProduct_comm]
    exact hb J K
  have hl : ∀ J, ‖inner ℂ (WithLp.toLp 2 (b J) : EuclideanSpace ℂ T₁)
      (WithLp.toLp 2 (star (N a)) : EuclideanSpace ℂ T₁)‖ = ‖(N *ᵥ b J) a‖ := by
    intro J
    show ‖star (N a) ⬝ᵥ star (b J)‖ = ‖N a ⬝ᵥ b J‖
    rw [Matrix.star_dotProduct_star, norm_star, dotProduct_comm]
  have hr : ‖(WithLp.toLp 2 (star (N a)) : EuclideanSpace ℂ T₁)‖ ^ 2 =
      ∑ a', ‖N a a'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl (fun a' _ => by
      simp only [Pi.star_apply, norm_star])
  calc ∑ J, ‖(N *ᵥ b J) a‖ ^ 2
      = ∑ J, ‖inner ℂ (WithLp.toLp 2 (b J) : EuclideanSpace ℂ T₁)
          (WithLp.toLp 2 (star (N a)) : EuclideanSpace ℂ T₁)‖ ^ 2 :=
        Finset.sum_congr rfl (fun J _ => by rw [hl J])
    _ ≤ ‖(WithLp.toLp 2 (star (N a)) : EuclideanSpace ℂ T₁)‖ ^ 2 :=
        hv.sum_inner_products_le _
    _ = ∑ a', ‖N a a'‖ ^ 2 := hr

omit [DecidableEq V] in
theorem quad_real {σ : Matrix V V ℂ} (hσ : σ.PosSemidef) (x : V → ℂ) :
    (star x ⬝ᵥ (σ *ᵥ x)).im = 0 ∧ 0 ≤ (star x ⬝ᵥ (σ *ᵥ x)).re := by
  obtain ⟨m, B, rfl⟩ := exists_gram_factor hσ
  rw [quad_gram B x, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, Finset.sum_nonneg (fun k _ => sq_nonneg ‖(B *ᵥ x) k‖)⟩

omit [DecidableEq V] in
theorem trace_real {σ : Matrix V V ℂ} (hσ : σ.PosSemidef) :
    σ.trace.im = 0 ∧ 0 ≤ σ.trace.re := by
  obtain ⟨m, B, rfl⟩ := exists_gram_factor hσ
  rw [trace_gram B, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => sq_nonneg ‖B k j‖))⟩

omit [DecidableEq V] in
theorem psd_cauchy_schwarz {σ : Matrix V V ℂ} (hσ : σ.PosSemidef) (x y : V → ℂ) :
    ‖star x ⬝ᵥ (σ *ᵥ y)‖ ≤
      Real.sqrt (star x ⬝ᵥ (σ *ᵥ x)).re * Real.sqrt (star y ⬝ᵥ (σ *ᵥ y)).re := by
  obtain ⟨m, B, rfl⟩ := exists_gram_factor hσ
  rw [quad_gram B x, quad_gram B y, dotProduct_gram B x y]
  simp only [Complex.ofReal_re]
  calc ‖star (B *ᵥ x) ⬝ᵥ (B *ᵥ y)‖ = ‖∑ k, star ((B *ᵥ x) k) * (B *ᵥ y) k‖ := rfl
    _ ≤ Real.sqrt (∑ k, ‖star ((B *ᵥ x) k)‖ ^ 2) * Real.sqrt (∑ k, ‖(B *ᵥ y) k‖ ^ 2) :=
      norm_sum_mul_le_sqrt_mul_sqrt (fun k => star ((B *ᵥ x) k)) (B *ᵥ y)
    _ = Real.sqrt (∑ k, ‖(B *ᵥ x) k‖ ^ 2) * Real.sqrt (∑ k, ‖(B *ᵥ y) k‖ ^ 2) := by
      simp only [norm_star]

omit [DecidableEq V] in
theorem quad_le_trace {σ : Matrix V V ℂ} (hσ : σ.PosSemidef) (y : V → ℂ) :
    (star y ⬝ᵥ (σ *ᵥ y)).re ≤ σ.trace.re * (star y ⬝ᵥ y).re := by
  obtain ⟨m, B, rfl⟩ := exists_gram_factor hσ
  rw [quad_gram B y, trace_gram B, star_dotProduct_self y]
  simp only [Complex.ofReal_re]
  calc ∑ k, ‖(B *ᵥ y) k‖ ^ 2 ≤ ∑ k, (∑ j, ‖B k j‖ ^ 2) * ∑ j, ‖y j‖ ^ 2 :=
        Finset.sum_le_sum (fun k _ => norm_sum_mul_sq_le (B k) y)
    _ = (∑ k, ∑ j, ‖B k j‖ ^ 2) * ∑ j, ‖y j‖ ^ 2 := by rw [Finset.sum_mul]
    _ = (∑ j, ∑ k, ‖B k j‖ ^ 2) * ∑ j, ‖y j‖ ^ 2 := by rw [Finset.sum_comm]

omit [DecidableEq V] [Fintype T₁] [DecidableEq T₁] [DecidableEq T₂] in
theorem margOf_posSemidef (e : T₁ × T₂ ≃ V) {σ : Matrix V V ℂ} (hσ : σ.PosSemidef) :
    (margOf e σ).PosSemidef := by
  obtain ⟨m, B, rfl⟩ := exists_gram_factor hσ
  rw [margOf_gram e B]
  exact Matrix.posSemidef_conjTranspose_mul_self (cutFactor e B)

omit [DecidableEq V] [DecidableEq T₁] [DecidableEq T₂] in
theorem trace_margOf (e : T₁ × T₂ ≃ V) (σ : Matrix V V ℂ) :
    (margOf e σ).trace = σ.trace := by
  show ∑ a, ∑ c, σ (e (a, c)) (e (a, c)) = ∑ v, σ v v
  calc ∑ a, ∑ c, σ (e (a, c)) (e (a, c)) = ∑ p : T₁ × T₂, σ (e p) (e p) :=
        (Fintype.sum_prod_type (fun p : T₁ × T₂ => σ (e p) (e p))).symm
    _ = ∑ v, σ v v := Equiv.sum_comp e (fun v => σ v v)

omit [DecidableEq V] [DecidableEq T₁] [DecidableEq T₂] in
theorem quad_tensor_le (e : T₁ × T₂ ≃ V) {σ : Matrix V V ℂ} (hσ : σ.PosSemidef)
    (x : T₁ → ℂ) (w : T₂ → ℂ) (hw : star w ⬝ᵥ w = 1) :
    (star (tensorOf e x w) ⬝ᵥ (σ *ᵥ tensorOf e x w)).re ≤
      (star x ⬝ᵥ (margOf e σ *ᵥ x)).re := by
  obtain ⟨m, B, rfl⟩ := exists_gram_factor hσ
  have hw' : ∑ c, ‖w c‖ ^ 2 = 1 := by
    have h := congrArg Complex.re hw
    rw [star_dotProduct_self, Complex.ofReal_re, Complex.one_re] at h
    exact h
  rw [margOf_gram e B, quad_gram B (tensorOf e x w), quad_gram (cutFactor e B) x]
  simp only [Complex.ofReal_re]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [mulVec_tensorOf e B x w k]
  refine (norm_sum_mul_sq_le (fun c => ∑ a, B k (e (a, c)) * x a) w).trans ?_
  rw [hw', mul_one]
  exact le_rfl

omit [DecidableEq T₁] in
theorem sum_diag_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → T₁ → ℂ)
    (hb : ∀ J K, star (b J) ⬝ᵥ b K = if J = K then 1 else 0) (N : Matrix T₁ T₁ ℂ) :
    ∑ J, ‖star (b J) ⬝ᵥ (N *ᵥ b J)‖ ^ 2 ≤ ∑ a, ∑ a', ‖N a a'‖ ^ 2 := by
  have hstep : ∀ J, ‖star (b J) ⬝ᵥ (N *ᵥ b J)‖ ^ 2 ≤ ∑ a, ‖(N *ᵥ b J) a‖ ^ 2 := by
    intro J
    have h1 : ∑ a, ‖b J a‖ ^ 2 = 1 := by
      have h := congrArg Complex.re (hb J J)
      rw [ite_eq_left rfl, star_dotProduct_self, Complex.ofReal_re, Complex.one_re] at h
      exact h
    calc ‖star (b J) ⬝ᵥ (N *ᵥ b J)‖ ^ 2 = ‖∑ a, star (b J a) * (N *ᵥ b J) a‖ ^ 2 := rfl
      _ ≤ (∑ a, ‖star (b J a)‖ ^ 2) * ∑ a, ‖(N *ᵥ b J) a‖ ^ 2 :=
        norm_sum_mul_sq_le (fun a => star (b J a)) (N *ᵥ b J)
      _ = ∑ a, ‖(N *ᵥ b J) a‖ ^ 2 := by simp only [norm_star, h1, one_mul]
  calc ∑ J, ‖star (b J) ⬝ᵥ (N *ᵥ b J)‖ ^ 2 ≤ ∑ J, ∑ a, ‖(N *ᵥ b J) a‖ ^ 2 :=
        Finset.sum_le_sum (fun J _ => hstep J)
    _ = ∑ a, ∑ J, ‖(N *ᵥ b J) a‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ a, ∑ a', ‖N a a'‖ ^ 2 := Finset.sum_le_sum (fun a _ => bessel_row b hb N a)

omit [DecidableEq T₁] in
theorem purity_eq {N : Matrix T₁ T₁ ℂ} (hN : N.IsHermitian) :
    (N * N).trace.re = ∑ a, ∑ a', ‖N a a'‖ ^ 2 := by
  have h : (N * N).trace = ((∑ a, ∑ a', ‖N a a'‖ ^ 2 : ℝ) : ℂ) := by
    show ∑ a, ∑ a', N a a' * N a' a = ((∑ a, ∑ a', ‖N a a'‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [← hN.apply a' a, mul_comm]
    exact star_mul_self_eq_norm_sq (N a a')
  rw [h, Complex.ofReal_re]

theorem purity_le {N : Matrix T₁ T₁ ℂ} (hN : N.PosSemidef) (l : ℝ)
    (h : (l • (1 : Matrix T₁ T₁ ℂ) - N).PosSemidef) :
    (N * N).trace.re ≤ l * N.trace.re := by
  obtain ⟨m, B, hB⟩ := exists_gram_factor hN
  have hnn := (trace_real (h.mul_mul_conjTranspose_same B)).2
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hB, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re,
    smul_eq_mul] at hnn
  exact sub_nonneg.mp hnn

end

end B0031
