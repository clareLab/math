module

public import B0042.Renyi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace B0042

open Matrix Complex Statements
open scoped ComplexOrder

noncomputable section

section Holder

variable {T₁ T₂ W ι : Type*} [Fintype T₁] [Fintype ι] [DecidableEq ι]

private theorem exists_gram {N : Matrix T₁ T₁ ℂ} (hN : N.PosSemidef) :
    ∃ (m : ℕ) (B : Matrix (Fin m) T₁ ℂ), N = Bᴴ * B := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hN
  refine ⟨m, Matrix.of fun k j => star (v k j), ?_⟩
  rw [hv]
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply, star_star]

theorem bessel_sum (b : ι → T₁ → ℂ) (hb : ∀ J K, star (b J) ⬝ᵥ b K = if J = K then 1 else 0)
    (r : T₁ → ℂ) : ∑ J, ‖star (b J) ⬝ᵥ r‖ ^ 2 ≤ ∑ a, ‖r a‖ ^ 2 := by
  have hv : Orthonormal ℂ (fun J => (WithLp.toLp 2 (b J) : EuclideanSpace ℂ T₁)) := by
    rw [orthonormal_iff_ite]
    intro J K
    show b K ⬝ᵥ star (b J) = if J = K then 1 else 0
    rw [dotProduct_comm]
    exact hb J K
  have hl : ∀ J, ‖inner ℂ (WithLp.toLp 2 (b J) : EuclideanSpace ℂ T₁)
      (WithLp.toLp 2 r : EuclideanSpace ℂ T₁)‖ = ‖star (b J) ⬝ᵥ r‖ := by
    intro J
    show ‖r ⬝ᵥ star (b J)‖ = ‖star (b J) ⬝ᵥ r‖
    rw [dotProduct_comm]
  calc ∑ J, ‖star (b J) ⬝ᵥ r‖ ^ 2
      = ∑ J, ‖inner ℂ (WithLp.toLp 2 (b J) : EuclideanSpace ℂ T₁)
          (WithLp.toLp 2 r : EuclideanSpace ℂ T₁)‖ ^ 2 :=
        Finset.sum_congr rfl fun J _ => by rw [hl J]
    _ ≤ ‖(WithLp.toLp 2 r : EuclideanSpace ℂ T₁)‖ ^ 2 := hv.sum_inner_products_le _
    _ = ∑ a, ‖r a‖ ^ 2 := EuclideanSpace.norm_sq_eq _

theorem sum_quad_le_trace {N : Matrix T₁ T₁ ℂ} (hN : N.PosSemidef) (b : ι → T₁ → ℂ)
    (hb : ∀ J K, star (b J) ⬝ᵥ b K = if J = K then 1 else 0) :
    ∑ J, (star (b J) ⬝ᵥ (N *ᵥ b J)).re ≤ N.trace.re := by
  obtain ⟨m, B, rfl⟩ := exists_gram hN
  have hgram : ∀ x : T₁ → ℂ, star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) :=
    fun x => by rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  have htr : (Bᴴ * B).trace.re = ∑ k, ∑ j, ‖B k j‖ ^ 2 := by
    have h : (Bᴴ * B).trace = ((∑ j, ∑ k, ‖B k j‖ ^ 2 : ℝ) : ℂ) := by
      show ∑ j, ∑ k, star (B k j) * B k j = ((∑ j, ∑ k, ‖B k j‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_pow]
      exact Complex.conj_mul' (B k j)
    rw [h, Complex.ofReal_re]
    exact Finset.sum_comm
  have hrow : ∀ J k, ‖(B *ᵥ b J) k‖ = ‖star (b J) ⬝ᵥ star (fun j => B k j)‖ := by
    intro J k
    rw [Matrix.star_dotProduct_star, norm_star]
    rfl
  calc ∑ J, (star (b J) ⬝ᵥ ((Bᴴ * B) *ᵥ b J)).re
      = ∑ J, ∑ k, ‖(B *ᵥ b J) k‖ ^ 2 :=
        Finset.sum_congr rfl fun J _ => by
          rw [hgram, star_dotProduct_self_eq, Complex.ofReal_re]
          rfl
    _ = ∑ k, ∑ J, ‖(B *ᵥ b J) k‖ ^ 2 := Finset.sum_comm
    _ = ∑ k, ∑ J, ‖star (b J) ⬝ᵥ star (fun j => B k j)‖ ^ 2 := by simp only [hrow]
    _ ≤ ∑ k, ∑ j, ‖star (fun j => B k j) j‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => bessel_sum b hb _
    _ = (Bᴴ * B).trace.re := by
        rw [htr]
        simp only [Pi.star_apply, norm_star]

omit [Fintype T₁] [DecidableEq ι] in
theorem sum_rpow_interp (q : ι → ℝ) (hq : ∀ J, 0 ≤ q J) {ρ : ℝ} (h₁ : 1 < ρ) (h₂ : ρ ≤ 2) :
    ∑ J, q J ^ ρ ≤ (∑ J, q J) ^ (2 - ρ) * (∑ J, q J ^ 2) ^ (ρ - 1) := by
  rcases h₂.lt_or_eq with h₂ | rfl
  swap
  · norm_num [Real.rpow_two]
  have h2ρ : 0 < 2 - ρ := by linarith
  have hρ1 : 0 < ρ - 1 := by linarith
  have hne : ρ - 1 ≠ 0 := hρ1.ne'
  have hpq : Real.HolderConjugate (1 / (2 - ρ)) (1 / (ρ - 1)) :=
    ⟨by rw [one_div, one_div, inv_inv, inv_inv, inv_one]; ring, one_div_pos.mpr h2ρ,
      one_div_pos.mpr hρ1⟩
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun J => q J ^ (2 - ρ)) (g := fun J => q J ^ (2 * (ρ - 1))) hpq
    (fun J _ => Real.rpow_nonneg (hq J) _) (fun J _ => Real.rpow_nonneg (hq J) _)
  have e1 : ∀ J, q J ^ (2 - ρ) * q J ^ (2 * (ρ - 1)) = q J ^ ρ := fun J => by
    rw [← Real.rpow_add' (hq J) (by linarith)]
    congr 1
    ring
  have e2 : ∀ J, (q J ^ (2 - ρ)) ^ (1 / (2 - ρ)) = q J := fun J => by
    rw [← Real.rpow_mul (hq J), mul_one_div_cancel h2ρ.ne', Real.rpow_one]
  have e3 : ∀ J, (q J ^ (2 * (ρ - 1))) ^ (1 / (ρ - 1)) = q J ^ 2 := fun J => by
    rw [← Real.rpow_mul (hq J), show 2 * (ρ - 1) * (1 / (ρ - 1)) = 2 by
      rw [mul_assoc, mul_one_div_cancel hne, mul_one], Real.rpow_two]
  simp only [e1, e2, e3, one_div_one_div] at hH
  exact hH

private theorem purity_nonneg {T : Type*} [Fintype T] {M : Matrix T T ℂ} (hM : M.PosSemidef) :
    0 ≤ (M * M).trace.re := by
  rw [B0031.purity_eq hM.isHermitian]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype T₁] in
private theorem tensorOf_apply_mk {V : Type*} (e : T₁ × T₂ ≃ V) (u : T₁ → ℂ) (v : T₂ → ℂ)
    (a : T₁) (c : T₂) : B0031.tensorOf e u v (e (a, c)) = u a * v c := by
  show u (e.symm (e (a, c))).1 * v (e.symm (e (a, c))).2 = u a * v c
  simp only [Equiv.symm_apply_apply]

theorem holder_bipartite [Fintype T₂] [Fintype W] (e : T₁ × T₂ ≃ W) {σ : Matrix W W ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1 / 4)
    (b : ι → T₁ → ℂ) (hb : ∀ J K, star (b J) ⬝ᵥ b K = if J = K then 1 else 0)
    (w : ι → T₂ → ℂ) (hw : ∀ J, star (w J) ⬝ᵥ w J = 1) (c : ι → ℂ) (φ : W → ℂ)
    (hφ : ∀ a v, φ (e (a, v)) = ∑ J, c J * b J a * w J v) (x : W → ℂ) :
    ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ Real.sqrt (star x ⬝ᵥ (σ *ᵥ x)).re *
      (B0031.margOf e σ * B0031.margOf e σ).trace.re ^ s *
      (∑ J, ‖c J‖ ^ (2 / (1 + 2 * s))) ^ ((1 + 2 * s) / 2) := by
  have hM : (B0031.margOf e σ).PosSemidef := B0031.margOf_posSemidef e hσ
  have hφ' : φ = ∑ J, c J • B0031.tensorOf e (b J) (w J) := by
    funext y
    obtain ⟨⟨a, v⟩, rfl⟩ := e.surjective y
    rw [hφ a v, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, tensorOf_apply_mk]
    ring
  have hlin : star x ⬝ᵥ (σ *ᵥ φ) =
      ∑ J, c J * (star x ⬝ᵥ (σ *ᵥ B0031.tensorOf e (b J) (w J))) := by
    rw [hφ', Matrix.dotProduct_mulVec, _root_.dotProduct_sum]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [_root_.dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec]
  obtain ⟨q, hq⟩ : ∃ q : ι → ℝ, ∀ J,
      q J = (star (B0031.tensorOf e (b J) (w J)) ⬝ᵥ (σ *ᵥ B0031.tensorOf e (b J) (w J))).re :=
    ⟨fun J => (star (B0031.tensorOf e (b J) (w J)) ⬝ᵥ
      (σ *ᵥ B0031.tensorOf e (b J) (w J))).re, fun _ => rfl⟩
  set S := Real.sqrt (star x ⬝ᵥ (σ *ᵥ x)).re with hS
  set P := (B0031.margOf e σ * B0031.margOf e σ).trace.re with hP
  set Kc := ∑ J, ‖c J‖ ^ (2 / (1 + 2 * s)) with hKc
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Real.sqrt_nonneg _
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    exact Finset.sum_nonneg (fun J _ => Real.rpow_nonneg (norm_nonneg (c J)) _)
  have hq0 : ∀ J, 0 ≤ q J := fun J => by
    rw [hq J]
    exact (B0031.quad_real hσ (B0031.tensorOf e (b J) (w J))).2
  have hqd : ∀ J, q J ≤ (star (b J) ⬝ᵥ (B0031.margOf e σ *ᵥ b J)).re := fun J => by
    rw [hq J]
    exact B0031.quad_tensor_le e hσ (b J) (w J) (hw J)
  have h2 : ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ ∑ J, ‖c J‖ * (S * Real.sqrt (q J)) := by
    rw [hlin]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun J _ => ?_))
    rw [norm_mul, hq J, hS]
    exact mul_le_mul_of_nonneg_left (B0031.psd_cauchy_schwarz hσ x _) (norm_nonneg _)
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact purity_nonneg hM
  have hsq : ∑ J, q J ^ 2 ≤ P := by
    calc ∑ J, q J ^ 2 ≤ ∑ J, ‖star (b J) ⬝ᵥ (B0031.margOf e σ *ᵥ b J)‖ ^ 2 := by
          refine Finset.sum_le_sum (fun J _ => ?_)
          have h0 := hq0 J
          have h1 : q J ≤ ‖star (b J) ⬝ᵥ (B0031.margOf e σ *ᵥ b J)‖ :=
            (hqd J).trans (Complex.re_le_norm _)
          nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1),
            mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1)]
      _ ≤ ∑ a, ∑ a', ‖B0031.margOf e σ a a'‖ ^ 2 := B0031.sum_diag_sq_le b hb _
      _ = P := by
          rw [hP]
          exact (B0031.purity_eq hM.isHermitian).symm
  have hsum1 : ∑ J, q J ≤ 1 := by
    calc ∑ J, q J ≤ ∑ J, (star (b J) ⬝ᵥ (B0031.margOf e σ *ᵥ b J)).re :=
          Finset.sum_le_sum fun J _ => hqd J
      _ ≤ (B0031.margOf e σ).trace.re := sum_quad_le_trace hM b hb
      _ = σ.trace.re := by rw [B0031.trace_margOf]
      _ ≤ 1 := htr
  have h12 : 0 < 1 - 2 * s := by linarith
  have h12ne : 1 - 2 * s ≠ 0 := h12.ne'
  have h12' : 0 < 1 + 2 * s := by linarith
  have hp : Real.HolderConjugate (2 / (1 - 2 * s)) (2 / (1 + 2 * s)) :=
    ⟨by rw [inv_div, inv_div, inv_one]; ring, div_pos two_pos h12, div_pos two_pos h12'⟩
  have hH : ∑ J, Real.sqrt (q J) * ‖c J‖ ≤
      (∑ J, Real.sqrt (q J) ^ (2 / (1 - 2 * s))) ^ (1 / (2 / (1 - 2 * s))) *
        Kc ^ (1 / (2 / (1 + 2 * s))) := by
    rw [hKc]
    exact Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
      (f := fun J => Real.sqrt (q J)) (g := fun J => ‖c J‖) hp
      (fun J _ => Real.sqrt_nonneg (q J)) (fun J _ => norm_nonneg (c J))
  have hρ1 : 1 < 1 / (1 - 2 * s) := by
    rw [lt_div_iff₀ h12]
    linarith
  have hρ2 : 1 / (1 - 2 * s) ≤ 2 := by
    rw [div_le_iff₀ h12]
    linarith
  have hsqrt : ∀ J, Real.sqrt (q J) ^ (2 / (1 - 2 * s)) = q J ^ (1 / (1 - 2 * s)) := fun J => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hq0 J)]
    congr 1
    ring
  have hint := sum_rpow_interp q hq0 hρ1 hρ2
  have hA : (∑ J, q J) ^ (2 - 1 / (1 - 2 * s)) ≤ 1 :=
    Real.rpow_le_one (Finset.sum_nonneg fun J _ => hq0 J) hsum1 (by linarith)
  have hB : (∑ J, q J ^ 2) ^ (1 / (1 - 2 * s) - 1) ≤ P ^ (1 / (1 - 2 * s) - 1) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun J _ => sq_nonneg _) hsq (by linarith)
  have hsumρ : ∑ J, q J ^ (1 / (1 - 2 * s)) ≤ P ^ (1 / (1 - 2 * s) - 1) := by
    calc ∑ J, q J ^ (1 / (1 - 2 * s))
        ≤ (∑ J, q J) ^ (2 - 1 / (1 - 2 * s)) * (∑ J, q J ^ 2) ^ (1 / (1 - 2 * s) - 1) := hint
      _ ≤ 1 * P ^ (1 / (1 - 2 * s) - 1) :=
          mul_le_mul hA hB (Real.rpow_nonneg (Finset.sum_nonneg fun J _ => sq_nonneg _) _)
            zero_le_one
      _ = P ^ (1 / (1 - 2 * s) - 1) := one_mul _
  have hroot : (∑ J, q J ^ (1 / (1 - 2 * s))) ^ (1 / (2 / (1 - 2 * s))) ≤ P ^ s := by
    calc (∑ J, q J ^ (1 / (1 - 2 * s))) ^ (1 / (2 / (1 - 2 * s)))
        ≤ (P ^ (1 / (1 - 2 * s) - 1)) ^ (1 / (2 / (1 - 2 * s))) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun J _ => Real.rpow_nonneg (hq0 J) _) hsumρ
            (one_div_nonneg.mpr (div_nonneg zero_le_two h12.le))
      _ = P ^ s := by
          rw [← Real.rpow_mul hP0]
          congr 1
          rw [one_div_div, div_sub_one h12ne, div_mul_div_comm,
            div_eq_iff (mul_ne_zero h12ne two_ne_zero)]
          ring
  have he' : (1 : ℝ) / (2 / (1 + 2 * s)) = (1 + 2 * s) / 2 := one_div_div _ _
  simp only [hsqrt, he'] at hH
  calc ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ ∑ J, ‖c J‖ * (S * Real.sqrt (q J)) := h2
    _ = S * ∑ J, Real.sqrt (q J) * ‖c J‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun J _ => by ring
    _ ≤ S * ((∑ J, q J ^ (1 / (1 - 2 * s))) ^ (1 / (2 / (1 - 2 * s))) *
          Kc ^ ((1 + 2 * s) / 2)) := mul_le_mul_of_nonneg_left hH hS0
    _ ≤ S * (P ^ s * Kc ^ ((1 + 2 * s) / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hKc0 _)) hS0
    _ = S * P ^ s * Kc ^ ((1 + 2 * s) / 2) := (mul_assoc _ _ _).symm

end Holder

variable {V T₁ T₂ T₃ T₄ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]
  [DecidableEq T₂] [Fintype T₃] [DecidableEq T₃] [Fintype T₄] [DecidableEq T₄]

def overlap (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) {n : ℕ} (σ : Matrix (Fin n → V) (Fin n → V) ℂ)
    (z : ℂ) : ℂ :=
  star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow (complexModularFlow e ψ z) n)

omit [DecidableEq T₂] in
theorem overlap_differentiable (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) {n : ℕ}
    (σ : Matrix (Fin n → V) (Fin n → V) ℂ) : Differentiable ℂ (overlap e ψ σ) := by
  have hdef : overlap e ψ σ =
      fun z => ∑ x, star (tpow ψ n) x * ∑ y, σ x y * tpow (complexModularFlow e ψ z) n y := rfl
  have hp : ∀ y : Fin n → V,
      Differentiable ℂ (fun z => tpow (complexModularFlow e ψ z) n y) := fun y => by
    unfold tpow
    exact Differentiable.fun_finsetProd fun k _ => complexModularFlow_differentiable e ψ (y k)
  rw [hdef]
  exact Differentiable.fun_sum fun x _ =>
    (Differentiable.fun_sum fun y _ => (hp y).const_mul (σ x y)).const_mul _

omit [DecidableEq T₂] in
theorem overlap_zero (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) {n : ℕ}
    (σ : Matrix (Fin n → V) (Fin n → V) ℂ) :
    overlap e ψ σ 0 = star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n) := by
  rw [overlap, complexModularFlow_zero]

omit [DecidableEq T₂] in
theorem norm_overlap_le (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) {n : ℕ}
    {σ : Matrix (Fin n → V) (Fin n → V) ℂ} (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    {z : ℂ} {a : ℝ}
    (ha : ∑ k, eig e ψ k * Real.exp (2 * z.re * centeredLogEig e ψ k) ≤ Real.exp (2 * a)) :
    ‖overlap e ψ σ z‖ ≤ Real.sqrt (overlap e ψ σ 0).re * Real.exp (n * a) := by
  have hN0 : 0 ≤ ∑ k, eig e ψ k * Real.exp (2 * z.re * centeredLogEig e ψ k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (eig_nonneg e ψ k) (Real.exp_pos _).le
  have hQ :
      (star (tpow (complexModularFlow e ψ z) n) ⬝ᵥ (σ *ᵥ tpow (complexModularFlow e ψ z) n)).re ≤
        Real.exp (n * a) ^ 2 := by
    calc _ ≤ σ.trace.re *
            (star (tpow (complexModularFlow e ψ z) n) ⬝ᵥ tpow (complexModularFlow e ψ z) n).re :=
          B0031.quad_le_trace hσ _
      _ ≤ 1 * Real.exp (2 * a) ^ n := by
          rw [star_dotProduct_self_eq, Complex.ofReal_re, sqNorm_tpow, sqNorm_complexModularFlow]
          exact mul_le_mul htr (pow_le_pow_left₀ hN0 ha n) (pow_nonneg hN0 n) zero_le_one
      _ = Real.exp (n * a) ^ 2 := by
          rw [one_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  rw [overlap_zero]
  calc ‖overlap e ψ σ z‖ ≤ _ :=
        B0031.psd_cauchy_schwarz hσ (tpow ψ n) (tpow (complexModularFlow e ψ z) n)
    _ ≤ _ := mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt hQ).trans_eq (Real.sqrt_sq (Real.exp_pos _).le)) (Real.sqrt_nonneg _)

omit [Fintype V] [DecidableEq T₂] in
private theorem norm_coeff_rpow (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (y : ℝ) (k : T₁) :
    ‖cexp ((1 / 4 + y * I) * centeredLogEig e ψ k) * (Real.sqrt (eig e ψ k) : ℂ)‖ ^ ((4 : ℝ) / 3) =
      eig e ψ k * Real.exp (vnEntropy e ψ / 3) := by
  have hre : ((1 / 4 + y * I : ℂ) * (centeredLogEig e ψ k : ℂ)).re = centeredLogEig e ψ k / 4 := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    norm_num
    ring
  rw [norm_mul, Complex.norm_exp, hre, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rcases (eig_nonneg e ψ k).eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, mul_zero, Real.zero_rpow (by norm_num), zero_mul]
  · have hs : Real.sqrt (eig e ψ k) = Real.exp (Real.log (eig e ψ k) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
      congr 1
      ring
    rw [hs, ← Real.exp_add, ← Real.exp_mul, centeredLogEig]
    rw [show (Real.log (eig e ψ k) + vnEntropy e ψ) / 4 + Real.log (eig e ψ k) / 2 =
      (Real.log (eig e ψ k) + vnEntropy e ψ / 3) * (3 / 4) by ring]
    rw [show (Real.log (eig e ψ k) + vnEntropy e ψ / 3) * (3 / 4) * (4 / 3) =
      Real.log (eig e ψ k) + vnEntropy e ψ / 3 by ring]
    rw [Real.exp_add, Real.exp_log hpos]

theorem norm_overlap_quarter (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {n : ℕ}
    {σ : Matrix (Fin n → V) (Fin n → V) ℂ} (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) {δ : ℝ}
    (hX : (B0031.margOf (piProdEquiv e n) σ * B0031.margOf (piProdEquiv e n) σ).trace.re ≤
      Real.exp (-(n * (vnEntropy e ψ - δ)))) (y : ℝ) :
    ‖overlap e ψ σ (1 / 4 + y * I)‖ ≤ Real.sqrt (overlap e ψ σ 0).re * Real.exp (n * δ / 4) := by
  obtain ⟨x₀⟩ := nonempty_of_unit hψ
  set b := eigv e ψ with hb
  have hbo : IsONB b := by
    rw [hb]
    exact isONB_eigv e ψ
  have hdec : ∀ u v, complexModularFlow e ψ (1 / 4 + y * I) (e (u, v)) =
      ∑ k, (cexp ((1 / 4 + y * I) * centeredLogEig e ψ k) * (Real.sqrt (eig e ψ k) : ℂ)) *
        b k u * normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ k) v := by
    intro u v
    rw [complexModularFlow_apply, hb]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrFun (smul_normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ k)) v
    rw [Pi.smul_apply, smul_eq_mul, ← eig_eq_sqNorm] at h
    rw [← h]
    ring
  have hkey := holder_bipartite (ι := Fin n → T₁) (piProdEquiv e n) hσ htr (s := 1 / 4)
    (by norm_num) le_rfl (fun J u => ∏ k, b (J k) (u k))
    (fun J J' => prod_orthonormal b hbo.orth J J')
    (fun J v => ∏ k, normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ (J k)) (v k))
    (fun J => prod_unit (fun k => normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ k))
      (fun k => normalized_unit _ _) J)
    (fun J => ∏ k, (cexp ((1 / 4 + y * I) * centeredLogEig e ψ (J k)) *
      (Real.sqrt (eig e ψ (J k)) : ℂ)))
    (tpow (complexModularFlow e ψ (1 / 4 + y * I)) n)
    (tpow_decomp e (complexModularFlow e ψ (1 / 4 + y * I))
      (fun k => cexp ((1 / 4 + y * I) * centeredLogEig e ψ k) * (Real.sqrt (eig e ψ k) : ℂ))
      b (fun k => normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ k)) hdec n)
    (tpow ψ n)
  rw [show (2 : ℝ) / (1 + 2 * (1 / 4)) = 4 / 3 by norm_num,
    show ((1 : ℝ) + 2 * (1 / 4)) / 2 = 3 / 4 by norm_num] at hkey
  have hP0 := purity_nonneg (B0031.margOf_posSemidef (piProdEquiv e n) hσ)
  have hP4 : (B0031.margOf (piProdEquiv e n) σ * B0031.margOf (piProdEquiv e n) σ).trace.re ^
      ((1 : ℝ) / 4) ≤ Real.exp (-(n * (vnEntropy e ψ - δ)) * (1 / 4)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hP0 hX (by norm_num)
  have hS : (∑ J : Fin n → T₁, ‖∏ k, (cexp ((1 / 4 + y * I) * centeredLogEig e ψ (J k)) *
      (Real.sqrt (eig e ψ (J k)) : ℂ))‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) =
      Real.exp (vnEntropy e ψ * ((n : ℝ) / 4)) := by
    rw [sum_norm_prod_rpow (4 / 3)
      (fun k => cexp ((1 / 4 + y * I) * centeredLogEig e ψ k) * (Real.sqrt (eig e ψ k) : ℂ)) n]
    simp only [norm_coeff_rpow]
    rw [← Finset.sum_mul, sum_eig e hψ, one_mul, ← Real.exp_nat_mul, ← Real.exp_mul]
    congr 1
    ring
  calc ‖overlap e ψ σ (1 / 4 + y * I)‖
      ≤ Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re *
          (B0031.margOf (piProdEquiv e n) σ * B0031.margOf (piProdEquiv e n) σ).trace.re ^
            ((1 : ℝ) / 4) *
          (∑ J : Fin n → T₁, ‖∏ k, (cexp ((1 / 4 + y * I) * centeredLogEig e ψ (J k)) *
            (Real.sqrt (eig e ψ (J k)) : ℂ))‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := hkey
    _ = Real.sqrt (overlap e ψ σ 0).re *
          (B0031.margOf (piProdEquiv e n) σ * B0031.margOf (piProdEquiv e n) σ).trace.re ^
            ((1 : ℝ) / 4) *
          Real.exp (vnEntropy e ψ * ((n : ℝ) / 4)) := by rw [hS, overlap_zero]
    _ ≤ Real.sqrt (overlap e ψ σ 0).re * Real.exp (-(n * (vnEntropy e ψ - δ)) * (1 / 4)) *
          Real.exp (vnEntropy e ψ * ((n : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP4 (Real.sqrt_nonneg _))
          (Real.exp_pos _).le
    _ = Real.sqrt (overlap e ψ σ 0).re * Real.exp (n * δ / 4) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

omit [DecidableEq T₂] in
theorem norm_overlap_axis (e : T₁ × T₂ ≃ V) (eY : T₃ × T₄ ≃ V) {ψ : V → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {K t₀ Δ h δ : ℝ} (hKpos : 0 < K) (hK : LogRatioLE (eig e ψ) K)
    {b : T₃ → T₃ → ℂ} (hb : IsONB b) (hΔ : 0 < Δ)
    (hdrop : shannon (bornProb eY b (modularFlow e ψ t₀)) ≤ h - Δ) {n : ℕ}
    {σ : Matrix (Fin n → V) (Fin n → V) ℂ} (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    (hY : (B0031.margOf (piProdEquiv eY n) σ * B0031.margOf (piProdEquiv eY n) σ).trace.re ≤
      Real.exp (-(n * (h - δ)))) (hδ : δ ≤ Δ / 4) (t : ℝ)
    (ht : |t - t₀| ≤ tau K t₀ Δ (Fintype.card T₃)) :
    ‖overlap e ψ σ (t * I)‖ ≤ Real.sqrt (overlap e ψ σ 0).re *
      Real.exp (-(n * (sExp Δ (Fintype.card T₃) * Δ / 4))) := by
  obtain ⟨x₀⟩ := nonempty_of_unit hψ
  have hDpos : 0 < Fintype.card T₃ := card_pos_of_unit eY hψ
  have hs₀ := sExp_pos hΔ hDpos
  have hs₁ := sExp_le Δ (Fintype.card T₃)
  have hdec : ∀ u v, complexModularFlow e ψ (t * I) (eY (u, v)) =
      ∑ j, (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) : ℂ) * b j u *
        normalized (eY.symm x₀).2 (coef eY b (complexModularFlow e ψ (t * I)) j) v :=
    fun u v => eq_sum_coef_normalized hb eY (complexModularFlow e ψ (t * I)) (eY.symm x₀).2 u v
  have hkey := holder_bipartite (piProdEquiv eY n) hσ htr hs₀ (by linarith)
    (fun J u => ∏ k, b (J k) (u k)) (fun J J' => prod_orthonormal b hb.orth J J')
    (fun J v => ∏ k,
      normalized (eY.symm x₀).2 (coef eY b (complexModularFlow e ψ (t * I)) (J k)) (v k))
    (fun J => prod_unit
      (fun j => normalized (eY.symm x₀).2 (coef eY b (complexModularFlow e ψ (t * I)) j))
      (fun j => normalized_unit _ _) J)
    (fun J => ∏ k, (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) (J k)) : ℂ))
    (tpow (complexModularFlow e ψ (t * I)) n)
    (fun a c => tpow_decomp eY _ _ _ _ hdec n a c) (tpow ψ n)
  have hlog := log_lpNorm_interval e eY hψ hKpos hK hb h hΔ hdrop t ht
  set s := sExp Δ (Fintype.card T₃)
  have hnorm : ∀ j, ‖(Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) : ℂ)‖ =
      Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) :=
    fun j => Complex.norm_of_nonneg (Real.sqrt_nonneg _)
  have hsum0 :
      0 ≤ ∑ j, Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) ^ (2 / (1 + 2 * s)) :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hS : (∑ J : Fin n → T₃,
      ‖∏ k, (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) (J k)) : ℂ)‖ ^
        (2 / (1 + 2 * s))) ^ ((1 + 2 * s) / 2) =
      (lpNorm s fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j)) ^ n := by
    rw [sum_norm_prod_rpow (2 / (1 + 2 * s))
      (fun j => (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) : ℂ)) n]
    simp only [hnorm, lpNorm]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsum0, ← Real.rpow_natCast,
      ← Real.rpow_mul hsum0, mul_comm (n : ℝ)]
  set Nb := lpNorm s fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) with hNb
  have hNb1 : 1 ≤ Nb := by
    rw [hNb]
    exact one_le_lpNorm_complexModularFlow e eY hψ hb hs₀ t
  have hNbe : Nb ≤ Real.exp (s * (h - Δ / 2)) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < Nb)]
    exact Real.exp_le_exp.2 hlog
  have hNbn : Nb ^ n ≤ Real.exp (s * (h - Δ / 2)) ^ n :=
    pow_le_pow_left₀ (by linarith) hNbe n
  have hP0 := purity_nonneg (B0031.margOf_posSemidef (piProdEquiv eY n) hσ)
  have hPs : (B0031.margOf (piProdEquiv eY n) σ * B0031.margOf (piProdEquiv eY n) σ).trace.re ^ s ≤
      Real.exp (-(n * (h - δ)) * s) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hP0 hY hs₀.le
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ‖overlap e ψ σ (t * I)‖
      ≤ Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re *
          (B0031.margOf (piProdEquiv eY n) σ * B0031.margOf (piProdEquiv eY n) σ).trace.re ^ s *
          (∑ J : Fin n → T₃,
            ‖∏ k, (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) (J k)) : ℂ)‖ ^
              (2 / (1 + 2 * s))) ^ ((1 + 2 * s) / 2) := hkey
    _ = Real.sqrt (overlap e ψ σ 0).re *
          (B0031.margOf (piProdEquiv eY n) σ * B0031.margOf (piProdEquiv eY n) σ).trace.re ^ s *
            Nb ^ n := by
        rw [hS, overlap_zero]
    _ ≤ Real.sqrt (overlap e ψ σ 0).re * Real.exp (-(n * (h - δ)) * s) *
          Real.exp (s * (h - Δ / 2)) ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPs (Real.sqrt_nonneg _)) hNbn
          (pow_nonneg (by linarith) n)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    _ ≤ Real.sqrt (overlap e ψ σ 0).re * Real.exp (-(n * (s * Δ / 4))) := by
        rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
        have h1 : s * (Δ / 4) ≤ s * (Δ / 2 - δ) := mul_le_mul_of_nonneg_left (by linarith) hs₀.le
        have h2 := mul_le_mul_of_nonneg_left h1 hn
        nlinarith

end

end B0042
