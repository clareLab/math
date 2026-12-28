module

public import B0173.Matrix.ExtremeEigenvalues
public import B0173.Qubit.SiteOperatorAlgebra
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

noncomputable section

def coefficientMatrix (x : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun a b => x (a, b)

theorem det_coefficientMatrix (x : Fin 2 × Fin 2 → ℂ) :
    (coefficientMatrix x).det = x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0) := by
  rw [det_fin_two]
  rfl

theorem mulVec_single_one_apply {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ)
    (i j : m) : (A *ᵥ Pi.single j 1) i = A i j := by
  simp [mulVec, dotProduct, Pi.single_apply]

theorem one_le_rank_of_ne_zero {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (h0 : A ≠ 0) : 1 ≤ A.rank := by
  rw [hA.rank_eq_card_non_zero_eigs, Nat.one_le_iff_ne_zero, Ne, Fintype.card_eq_zero_iff]
  intro hE
  apply h0
  rw [eq_diagonal_eigenvalues hA]
  have hd : diagonal (RCLike.ofReal ∘ hA.eigenvalues) = (0 : Matrix m m ℂ) := by
    ext i j
    have hi : hA.eigenvalues i = 0 := by
      by_contra h
      exact hE.false ⟨i, h⟩
    simp [diagonal_apply, hi]
  rw [hd, mul_zero, zero_mul]

theorem exists_outer_of_det_eq_zero (Y : Fin 2 → Fin 2 → ℂ)
    (hY : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 = 0) (h0 : Y ≠ 0) :
    ∃ v u : Fin 2 → ℂ, v ≠ 0 ∧ u ≠ 0 ∧ ∀ b a, Y b a = v b * u a := by
  by_cases h00 : Y 0 0 = 0
  · by_cases h01 : Y 0 1 = 0
    · refine ⟨![0, 1], Y 1, fun h => one_ne_zero (congrFun h 1), fun h => h0 ?_, ?_⟩
      · funext b a
        fin_cases b
        · fin_cases a
          · exact h00
          · exact h01
        · exact congrFun h a
      · simp only [Fin.forall_fin_two]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · show Y 0 0 = 0 * Y 1 0
          rw [h00, zero_mul]
        · show Y 0 1 = 0 * Y 1 1
          rw [h01, zero_mul]
        · show Y 1 0 = 1 * Y 1 0
          rw [one_mul]
        · show Y 1 1 = 1 * Y 1 1
          rw [one_mul]
    · refine ⟨![Y 0 1, Y 1 1], ![Y 0 0 / Y 0 1, 1], fun h => h01 (congrFun h 0),
        fun h => one_ne_zero (congrFun h 1), ?_⟩
      simp only [Fin.forall_fin_two]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · show Y 0 0 = Y 0 1 * (Y 0 0 / Y 0 1)
        rw [mul_div_assoc', eq_div_iff h01]
        ring
      · show Y 0 1 = Y 0 1 * 1
        rw [mul_one]
      · show Y 1 0 = Y 1 1 * (Y 0 0 / Y 0 1)
        rw [mul_div_assoc', eq_div_iff h01]
        linear_combination -hY
      · show Y 1 1 = Y 1 1 * 1
        rw [mul_one]
  · refine ⟨![Y 0 0, Y 1 0], ![1, Y 0 1 / Y 0 0], fun h => h00 (congrFun h 0),
      fun h => one_ne_zero (congrFun h 0), ?_⟩
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show Y 0 0 = Y 0 0 * 1
      rw [mul_one]
    · show Y 0 1 = Y 0 0 * (Y 0 1 / Y 0 0)
      rw [mul_div_assoc', eq_div_iff h00]
      ring
    · show Y 1 0 = Y 1 0 * 1
      rw [mul_one]
    · show Y 1 1 = Y 1 0 * (Y 0 1 / Y 0 0)
      rw [mul_div_assoc', eq_div_iff h00]
      linear_combination hY

theorem mul_sq_eq_of_kernel (u0 u1 w0 w1 m00 m01 m10 m11 : ℂ)
    (L0 : u0 * m00 + u1 * m10 = 0) (L1 : u0 * m01 + u1 * m11 = 0)
    (R0 : m00 * w0 + m01 * w1 = 0) (R1 : m10 * w0 + m11 * w1 = 0) :
    m00 * (w0 * u0 + w1 * u1) ^ 2 =
        u1 * w1 * (w1 * m00 * u1 - w1 * m01 * u0 - w0 * m10 * u1 + w0 * m11 * u0) ∧
      m01 * (w0 * u0 + w1 * u1) ^ 2 =
        u1 * (-w0) * (w1 * m00 * u1 - w1 * m01 * u0 - w0 * m10 * u1 + w0 * m11 * u0) ∧
      m10 * (w0 * u0 + w1 * u1) ^ 2 =
        (-u0) * w1 * (w1 * m00 * u1 - w1 * m01 * u0 - w0 * m10 * u1 + w0 * m11 * u0) ∧
      m11 * (w0 * u0 + w1 * u1) ^ 2 =
        (-u0) * (-w0) * (w1 * m00 * u1 - w1 * m01 * u0 - w0 * m10 * u1 + w0 * m11 * u0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (u1 * u0) * (w1 * R0 - w0 * R1) + (w0 * w1) * (u1 * L0 - u0 * L1) +
      (w0 * u0) * (w0 * L0 + w1 * L1)
  · linear_combination (u1 * u1) * (w1 * R0 - w0 * R1) + (w0 * (-w0)) * (u1 * L0 - u0 * L1) +
      (w0 * u1) * (w0 * L0 + w1 * L1)
  · linear_combination ((-u0) * u0) * (w1 * R0 - w0 * R1) + (w1 * w1) * (u1 * L0 - u0 * L1) +
      (w1 * u0) * (w0 * L0 + w1 * L1)
  · linear_combination ((-u0) * u1) * (w1 * R0 - w0 * R1) + (w1 * (-w0)) * (u1 * L0 - u0 * L1) +
      (w1 * u1) * (w0 * L0 + w1 * L1)

theorem star_mul_self_add_ne_zero {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    ((Complex.normSq (u 0) + Complex.normSq (u 1) : ℝ) : ℂ) ≠ 0 ∧
      star (u 0) * u 0 + star (u 1) * u 1 =
        ((Complex.normSq (u 0) + Complex.normSq (u 1) : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 < Complex.normSq (u 0) + Complex.normSq (u 1) := by
      by_contra h
      push Not at h
      have h0 : Complex.normSq (u 0) = 0 := le_antisymm (by
        linarith [Complex.normSq_nonneg (u 1)]) (Complex.normSq_nonneg _)
      have h1 : Complex.normSq (u 1) = 0 := le_antisymm (by
        linarith [Complex.normSq_nonneg (u 0)]) (Complex.normSq_nonneg _)
      apply hu
      funext a
      fin_cases a
      · exact Complex.normSq_eq_zero.1 h0
      · exact Complex.normSq_eq_zero.1 h1
    exact_mod_cast hpos.ne'
  · push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    rfl

def compression (p : Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  fun x b => if x.2 = b then p x.1 else 0

def compressionRight (q : Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  fun x a => if x.1 = a then q x.2 else 0

theorem compression_apply (M : TwoQubitMatrix) (p : Fin 2 → ℂ) (b b' : Fin 2) :
    ((compression p)ᴴ * M * compression p) b b' =
      star (p 0) * M (0, b) (0, b') * p 0 + star (p 0) * M (0, b) (1, b') * p 1 +
        star (p 1) * M (1, b) (0, b') * p 0 + star (p 1) * M (1, b) (1, b') * p 1 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [compression, apply_ite star, star_zero]
  revert b b'
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> ring

theorem compressionRight_apply (M : TwoQubitMatrix) (q : Fin 2 → ℂ) (a a' : Fin 2) :
    ((compressionRight q)ᴴ * M * compressionRight q) a a' =
      star (q 0) * M (a, 0) (a', 0) * q 0 + star (q 0) * M (a, 0) (a', 1) * q 1 +
        star (q 1) * M (a, 1) (a', 0) * q 0 + star (q 1) * M (a, 1) (a', 1) * q 1 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [compressionRight, apply_ite star, star_zero]
  revert a a'
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> ring

theorem rank_vecMulVec_eq_one {p : Fin 2 → ℂ} (hp : p ≠ 0) :
    (vecMulVec p (star p)).rank = 1 := by
  refine le_antisymm (rank_vecMulVec_le _ _)
    (one_le_rank_of_ne_zero (posSemidef_vecMulVec_self_star p).1 ?_)
  intro h
  apply hp
  funext a
  have h1 := congrFun (congrFun h a) a
  rw [vecMulVec_apply, Pi.star_apply, Matrix.zero_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at h1
  exact h1

theorem kronecker_of_rowKernel {M : TwoQubitMatrix} (hM : M.PosSemidef) {u : Fin 2 → ℂ}
    (hu : u ≠ 0) (hL : ∀ b c' b', u 0 * M (0, b) (c', b') + u 1 * M (1, b) (c', b') = 0) :
    ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosSemidef ∧
      M = P ⊗ₖ B := by
  have hR : ∀ c b b', M (c, b) (0, b') * star (u 0) + M (c, b) (1, b') * star (u 1) = 0 := by
    intro c b b'
    have h := congrArg star (hL b' c b)
    rw [star_add, star_mul', star_mul', hM.1.apply, hM.1.apply, star_zero] at h
    linear_combination h
  obtain ⟨hN, hNe⟩ := star_mul_self_add_ne_zero hu
  set Nr := Complex.normSq (u 0) + Complex.normSq (u 1) with hNr
  set p : Fin 2 → ℂ := ![u 1, -u 0] with hp
  have hp0 : p ≠ 0 := by
    intro h
    apply hu
    funext a
    fin_cases a
    · have := congrFun h 1
      simpa [hp] using this
    · exact congrFun h 0
  set B := ((1 / Nr ^ 2 : ℝ) : ℂ) • ((compression p)ᴴ * M * compression p) with hB
  refine ⟨vecMulVec p (star p), B, posSemidef_vecMulVec_self_star p, rank_vecMulVec_eq_one hp0,
    ?_, ?_⟩
  · have h := hM.mul_mul_conjTranspose_same (compression p)ᴴ
    rw [conjTranspose_conjTranspose] at h
    exact h.smul (Complex.zero_le_real.2 (by positivity))
  · ext ⟨a, b⟩ ⟨a', b'⟩
    rw [kronecker_apply, vecMulVec_apply, hB, Matrix.smul_apply, compression_apply, smul_eq_mul]
    obtain ⟨k00, k01, k10, k11⟩ := mul_sq_eq_of_kernel (u 0) (u 1) (star (u 0)) (star (u 1))
      (M (0, b) (0, b')) (M (0, b) (1, b')) (M (1, b) (0, b')) (M (1, b) (1, b'))
      (hL b 0 b') (hL b 1 b') (hR 0 b b') (hR 1 b b')
    rw [hNe] at k00 k01 k10 k11
    have hN2 : ((Nr : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hN
    have e : ∀ z : ℂ, z = z * ((Nr : ℝ) : ℂ) ^ 2 * (1 / ((Nr : ℝ) : ℂ) ^ 2) := fun z => by
      rw [mul_assoc, mul_one_div_cancel hN2, mul_one]
    have hp0' : p 0 = u 1 := rfl
    have hp1' : p 1 = -u 0 := rfl
    revert a a'
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · nth_rw 1 [e (M (0, b) (0, b'))]
      rw [k00]
      simp only [Pi.star_apply, hp0', hp1', star_neg]
      push_cast
      ring
    · nth_rw 1 [e (M (0, b) (1, b'))]
      rw [k01]
      simp only [Pi.star_apply, hp0', hp1', star_neg]
      push_cast
      ring
    · nth_rw 1 [e (M (1, b) (0, b'))]
      rw [k10]
      simp only [Pi.star_apply, hp0', hp1', star_neg]
      push_cast
      ring
    · nth_rw 1 [e (M (1, b) (1, b'))]
      rw [k11]
      simp only [Pi.star_apply, hp0', hp1', star_neg]
      push_cast
      ring

theorem kronecker_of_columnKernel {M : TwoQubitMatrix} (hM : M.PosSemidef) {v : Fin 2 → ℂ}
    (hv : v ≠ 0) (hL : ∀ a a' b', M (a, 0) (a', b') * v 0 + M (a, 1) (a', b') * v 1 = 0) :
    ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosSemidef ∧
      M = B ⊗ₖ P := by
  have hR : ∀ a a' d, M (a, d) (a', 0) * star (v 0) + M (a, d) (a', 1) * star (v 1) = 0 := by
    intro a a' d
    have h := congrArg star (hL a' a d)
    rw [star_add, star_mul', star_mul', hM.1.apply, hM.1.apply, star_zero] at h
    linear_combination h
  obtain ⟨hN, hNe⟩ := star_mul_self_add_ne_zero hv
  set Nr := Complex.normSq (v 0) + Complex.normSq (v 1) with hNr
  set q : Fin 2 → ℂ := ![v 1, -v 0] with hq
  have hq0 : q ≠ 0 := by
    intro h
    apply hv
    funext a
    fin_cases a
    · have := congrFun h 1
      simpa [hq] using this
    · exact congrFun h 0
  set B := ((1 / Nr ^ 2 : ℝ) : ℂ) • ((compressionRight q)ᴴ * M * compressionRight q) with hB
  refine ⟨vecMulVec q (star q), B, posSemidef_vecMulVec_self_star q, rank_vecMulVec_eq_one hq0,
    ?_, ?_⟩
  · have h := hM.mul_mul_conjTranspose_same (compressionRight q)ᴴ
    rw [conjTranspose_conjTranspose] at h
    exact h.smul (Complex.zero_le_real.2 (by positivity))
  · ext ⟨a, b⟩ ⟨a', b'⟩
    rw [kronecker_apply, vecMulVec_apply, hB, Matrix.smul_apply, compressionRight_apply,
      smul_eq_mul]
    obtain ⟨k00, k01, k10, k11⟩ := mul_sq_eq_of_kernel (v 0) (v 1) (star (v 0)) (star (v 1))
      (M (a, 0) (a', 0)) (M (a, 0) (a', 1)) (M (a, 1) (a', 0)) (M (a, 1) (a', 1))
      (by linear_combination hL a a' 0) (by linear_combination hL a a' 1) (hR a a' 0)
      (hR a a' 1)
    rw [hNe] at k00 k01 k10 k11
    have hN2 : ((Nr : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hN
    have e : ∀ z : ℂ, z = z * ((Nr : ℝ) : ℂ) ^ 2 * (1 / ((Nr : ℝ) : ℂ) ^ 2) := fun z => by
      rw [mul_assoc, mul_one_div_cancel hN2, mul_one]
    have hq0' : q 0 = v 1 := rfl
    have hq1' : q 1 = -v 0 := rfl
    revert b b'
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · nth_rw 1 [e (M (a, 0) (a', 0))]
      rw [k00]
      simp only [Pi.star_apply, hq0', hq1', star_neg]
      push_cast
      ring
    · nth_rw 1 [e (M (a, 0) (a', 1))]
      rw [k01]
      simp only [Pi.star_apply, hq0', hq1', star_neg]
      push_cast
      ring
    · nth_rw 1 [e (M (a, 1) (a', 0))]
      rw [k10]
      simp only [Pi.star_apply, hq0', hq1', star_neg]
      push_cast
      ring
    · nth_rw 1 [e (M (a, 1) (a', 1))]
      rw [k11]
      simp only [Pi.star_apply, hq0', hq1', star_neg]
      push_cast
      ring

theorem exists_kronecker_of_det_eq_zero {M : TwoQubitMatrix} (hM : M.PosSemidef)
    (hM0 : M ≠ 0) (h : ∀ y, (coefficientMatrix (M *ᵥ y)).det = 0) :
    ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosSemidef ∧
      (M = P ⊗ₖ B ∨ M = B ⊗ₖ P) := by
  simp only [det_coefficientMatrix] at h
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hM0 (by ext i j; exact h' i j)
  obtain ⟨X₁, hX₁⟩ : ∃ X : Fin 2 × Fin 2 → ℂ, X = M *ᵥ Pi.single j 1 := ⟨_, rfl⟩
  have hX₁i : X₁ i ≠ 0 := by
    rw [hX₁, mulVec_single_one_apply]
    exact hij
  have hd₁ := h (Pi.single j 1)
  rw [← hX₁] at hd₁
  obtain ⟨v, u, hv, hu, hvu⟩ := exists_outer_of_det_eq_zero
    ![![X₁ (1, 1), -X₁ (0, 1)], ![-X₁ (1, 0), X₁ (0, 0)]]
    (by
      show X₁ (1, 1) * X₁ (0, 0) - -X₁ (0, 1) * -X₁ (1, 0) = 0
      linear_combination hd₁)
    (by
      intro hY
      apply hX₁i
      have e1 : X₁ (1, 1) = 0 := congrFun (congrFun hY 0) 0
      have e2 : -X₁ (0, 1) = 0 := congrFun (congrFun hY 0) 1
      have e3 : -X₁ (1, 0) = 0 := congrFun (congrFun hY 1) 0
      have e4 : X₁ (0, 0) = 0 := congrFun (congrFun hY 1) 1
      obtain ⟨a, b⟩ := i
      fin_cases a <;> fin_cases b
      · exact e4
      · exact neg_eq_zero.1 e2
      · exact neg_eq_zero.1 e3
      · exact e1)
  have e00 : X₁ (1, 1) = v 0 * u 0 := hvu 0 0
  have e01 : -X₁ (0, 1) = v 0 * u 1 := hvu 0 1
  have e10 : -X₁ (1, 0) = v 1 * u 0 := hvu 1 0
  have e11 : X₁ (0, 0) = v 1 * u 1 := hvu 1 1
  have hcases : ∀ y, (u 0 * (M *ᵥ y) (0, 0) + u 1 * (M *ᵥ y) (1, 0) = 0 ∧
      u 0 * (M *ᵥ y) (0, 1) + u 1 * (M *ᵥ y) (1, 1) = 0) ∨
      ((M *ᵥ y) (0, 0) * v 0 + (M *ᵥ y) (0, 1) * v 1 = 0 ∧
        (M *ᵥ y) (1, 0) * v 0 + (M *ᵥ y) (1, 1) * v 1 = 0) := by
    intro y
    have hdet := h y
    have h1 := h (Pi.single j 1 + y)
    rw [mulVec_add, ← hX₁] at h1
    simp only [Pi.add_apply] at h1
    generalize M *ᵥ y = X at hdet h1 ⊢
    have hβ : u 0 * X (0, 0) * v 0 + u 0 * X (0, 1) * v 1 + u 1 * X (1, 0) * v 0 +
        u 1 * X (1, 1) * v 1 = 0 := by
      linear_combination h1 - hd₁ - hdet - X (0, 0) * e00 - X (1, 0) * e01 -
        X (0, 1) * e10 - X (1, 1) * e11
    have p00 : (u 0 * X (0, 0) + u 1 * X (1, 0)) * (X (0, 0) * v 0 + X (0, 1) * v 1) = 0 := by
      linear_combination X (0, 0) * hβ + (-u 1 * v 1) * hdet
    have p10 : (u 0 * X (0, 1) + u 1 * X (1, 1)) * (X (0, 0) * v 0 + X (0, 1) * v 1) = 0 := by
      linear_combination X (0, 1) * hβ + (u 1 * v 0) * hdet
    have p01 : (u 0 * X (0, 0) + u 1 * X (1, 0)) * (X (1, 0) * v 0 + X (1, 1) * v 1) = 0 := by
      linear_combination X (1, 0) * hβ + (u 0 * v 1) * hdet
    have p11 : (u 0 * X (0, 1) + u 1 * X (1, 1)) * (X (1, 0) * v 0 + X (1, 1) * v 1) = 0 := by
      linear_combination X (1, 1) * hβ + (-u 0 * v 0) * hdet
    by_cases hr0 : u 0 * X (0, 0) + u 1 * X (1, 0) = 0
    · by_cases hr1 : u 0 * X (0, 1) + u 1 * X (1, 1) = 0
      · exact Or.inl ⟨hr0, hr1⟩
      · exact Or.inr ⟨(mul_eq_zero.1 p10).resolve_left hr1,
          (mul_eq_zero.1 p11).resolve_left hr1⟩
    · exact Or.inr ⟨(mul_eq_zero.1 p00).resolve_left hr0, (mul_eq_zero.1 p01).resolve_left hr0⟩
  have hall : (∀ y, u 0 * (M *ᵥ y) (0, 0) + u 1 * (M *ᵥ y) (1, 0) = 0 ∧
      u 0 * (M *ᵥ y) (0, 1) + u 1 * (M *ᵥ y) (1, 1) = 0) ∨
      (∀ y, (M *ᵥ y) (0, 0) * v 0 + (M *ᵥ y) (0, 1) * v 1 = 0 ∧
        (M *ᵥ y) (1, 0) * v 0 + (M *ᵥ y) (1, 1) * v 1 = 0) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩ := hc
    have hcy := (hcases y).resolve_left (fun h' => hy h'.1 h'.2)
    have hcy' := (hcases y').resolve_right (fun h' => hy' h'.1 h'.2)
    have hs := hcases (y + y')
    rw [mulVec_add] at hs
    simp only [Pi.add_apply] at hs
    rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · exact hy (by linear_combination s1 - hcy'.1) (by linear_combination s2 - hcy'.2)
    · exact hy' (by linear_combination s1 - hcy.1) (by linear_combination s2 - hcy.2)
  rcases hall with hrow | hcol
  · obtain ⟨P, B, hP, hr, hB, hMPB⟩ := kronecker_of_rowKernel hM hu fun b c' b' => by
      have h' := hrow (Pi.single (c', b') 1)
      rw [mulVec_single_one_apply, mulVec_single_one_apply, mulVec_single_one_apply,
        mulVec_single_one_apply] at h'
      fin_cases b
      · exact h'.1
      · exact h'.2
    exact ⟨P, B, hP, hr, hB, Or.inl hMPB⟩
  · obtain ⟨P, B, hP, hr, hB, hMPB⟩ := kronecker_of_columnKernel hM hv fun a a' b' => by
      have h' := hcol (Pi.single (a', b') 1)
      rw [mulVec_single_one_apply, mulVec_single_one_apply, mulVec_single_one_apply,
        mulVec_single_one_apply] at h'
      fin_cases a
      · exact h'.1
      · exact h'.2
    exact ⟨P, B, hP, hr, hB, Or.inr hMPB⟩

theorem vecMulVec_star_mulVec {m : Type} [Fintype m] (A : Matrix m m ℂ) (v : m → ℂ) :
    vecMulVec (A *ᵥ v) (star (A *ᵥ v)) = A * vecMulVec v (star v) * Aᴴ := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

theorem vecMulVec_mul_self {m : Type} [Fintype m] (v : m → ℂ) :
    vecMulVec v (star v) * vecMulVec v (star v) = (star v ⬝ᵥ v) • vecMulVec v (star v) := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

theorem exists_le_of_mulVec {M : TwoQubitMatrix} (hM : M.PosSemidef) {y : Fin 2 × Fin 2 → ℂ}
    (hy : M *ᵥ y ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (M - (c : ℂ) • vecMulVec (M *ᵥ y) (star (M *ᵥ y))).PosSemidef := by
  obtain ⟨A, hA⟩ := exists_eq_conjTranspose_mul_self hM
  set w := A *ᵥ y with hw
  have hx : M *ᵥ y = Aᴴ *ᵥ w := by rw [hA, hw, mulVec_mulVec]
  have hw0 : w ≠ 0 := by
    intro h
    apply hy
    rw [hx, h, mulVec_zero]
  obtain ⟨r, hr, hwr⟩ : ∃ r : ℝ, 0 < r ∧ star w ⬝ᵥ w = (r : ℂ) := by
    refine ⟨∑ k, ‖w k‖ ^ 2, ?_, ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
        by_contra h'
        push Not at h'
        exact hw0 (funext h')
      exact lt_of_lt_of_le (by positivity : 0 < ‖w k‖ ^ 2)
        (single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => by positivity) (mem_univ k))
    · simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
  set V := vecMulVec w (star w) with hV
  set Q := (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - ((1 / r : ℝ) : ℂ) • V with hQ
  have hVH : Vᴴ = V := by
    rw [hV, conjTranspose_vecMulVec, star_star]
  have hQH : Qᴴ = Q := by
    rw [hQ, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hVH, Complex.star_def,
      Complex.conj_ofReal]
  have hQQ : Qᴴ * Q = Q := by
    rw [hQH, hQ]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    rw [hV, vecMulVec_mul_self, hwr, smul_smul]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have e : ((1 / r : ℝ) : ℂ) * (r : ℂ) = 1 := by
      push_cast
      rw [one_div_mul_cancel hr']
    rw [e, one_smul, sub_self, smul_zero, sub_zero]
  refine ⟨1 / r, by positivity, ?_⟩
  have e : (Q * A)ᴴ * (Q * A) =
      M - ((1 / r : ℝ) : ℂ) • vecMulVec (M *ᵥ y) (star (M *ᵥ y)) := by
    rw [hx, vecMulVec_star_mulVec, conjTranspose_conjTranspose, conjTranspose_mul]
    calc Aᴴ * Qᴴ * (Q * A) = Aᴴ * (Qᴴ * Q) * A := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * Q * A := by rw [hQQ]
      _ = _ := by
        rw [hQ, hV, hA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
          Matrix.smul_mul]
  rw [← e]
  exact posSemidef_conjTranspose_mul_self _

theorem exists_entangled_of_not_kronecker {M : TwoQubitMatrix} (hM : M.PosSemidef)
    (hM0 : M ≠ 0)
    (h : ¬ ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosSemidef ∧
      (M = P ⊗ₖ B ∨ M = B ⊗ₖ P)) :
    ∃ x : Fin 2 × Fin 2 → ℂ, (coefficientMatrix x).det ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧
      (M - (c : ℂ) • vecMulVec x (star x)).PosSemidef := by
  by_cases hy : ∃ y, (coefficientMatrix (M *ᵥ y)).det ≠ 0
  · obtain ⟨y, hdet⟩ := hy
    have hy0 : M *ᵥ y ≠ 0 := by
      intro h0
      apply hdet
      rw [h0, det_coefficientMatrix]
      simp
    exact ⟨M *ᵥ y, hdet, exists_le_of_mulVec hM hy0⟩
  · push Not at hy
    exact absurd (exists_kronecker_of_det_eq_zero hM hM0 hy) h

end

end B0173
