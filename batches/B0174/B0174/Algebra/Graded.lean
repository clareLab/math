module

public import B0174.Algebra.Evaluation
public import B0174.Rational.Main

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements Polynomial

noncomputable section

def nilpotentPart (γ : ℂ) : ℂ[X] := (X - C γ) + C (γ⁻¹ ^ 4) * (C γ - X) ^ 5

theorem natDegree_nilpotentPart (γ : ℂ) : (nilpotentPart γ).natDegree ≤ 5 := by
  unfold nilpotentPart
  compute_degree

theorem X_dvd_nilpotentPart (γ : ℂ) : X ∣ nilpotentPart γ := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  simp only [nilpotentPart, eval_add, eval_sub, eval_X, eval_C, eval_mul, eval_pow, zero_sub,
    sub_zero]
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  · field_simp
    ring

theorem aeval_nilpotentPart {U : Type*} [AddCommGroup U] [Module ℂ U] (γ : ℂ)
    (L : Module.End ℂ U) (hL : L ^ 5 = 0) :
    aeval (algebraMap ℂ (Module.End ℂ U) γ + L) (nilpotentPart γ) = L := by
  have h1 : aeval (algebraMap ℂ (Module.End ℂ U) γ + L) (X - C γ) = L := by
    rw [map_sub, aeval_X, aeval_C, add_sub_cancel_left]
  have h2 : aeval (algebraMap ℂ (Module.End ℂ U) γ + L) (C γ - X) = -L := by
    rw [map_sub, aeval_X, aeval_C, sub_add_cancel_left]
  rw [nilpotentPart, map_add, map_mul, h1, map_pow (aeval _) (C γ - X) 5, h2,
    Odd.neg_pow (by decide), hL, neg_zero,
    mul_zero, add_zero]

def piMapAlgHom (b : ℕ) {U : Type*} [AddCommGroup U] [Module ℂ U] :
    Module.End ℂ U →ₐ[ℂ] Module.End ℂ (Fin b → U) where
  toFun := piMap b
  map_one' := piMap_one b
  map_mul' := piMap_mul b
  map_zero' := by ext x j; rfl
  map_add' F G := by ext x j; rfl
  commutes' r := by ext x j; simp [Module.algebraMap_end_apply]

theorem aeval_piMap (b : ℕ) {U : Type*} [AddCommGroup U] [Module ℂ U] (F : Module.End ℂ U)
    (f : ℂ[X]) : aeval (piMap b F) f = piMap b (aeval F f) :=
  aeval_algHom_apply (piMapAlgHom b) F f

variable {p : ℕ} [Fact p.Prime] {s h N : ℕ}

def gradedPi (b : ℕ) (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) :
    (Fin b → Fin N → ℂ) ≃ₗ[ℂ] (Fin b → Monomial → Fin s × Fin (planeDim p) → ℂ) :=
  LinearEquiv.piCongrRight fun _ => gradedCoord ℂ e

def gradedEmbedding (b : ℕ) (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) {M : ℕ}
    (hM : b * N ≤ M) : (Fin b → Monomial → Fin s × Fin (planeDim p) → ℂ) →ₗ[ℂ] (Fin M → ℂ) :=
  padExt hM ∘ₗ (blockCoord b N).symm.toLinearMap ∘ₗ (gradedPi b e).symm.toLinearMap

def gradedProjection (b : ℕ) (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) {M : ℕ}
    (hM : b * N ≤ M) : (Fin M → ℂ) →ₗ[ℂ] (Fin b → Monomial → Fin s × Fin (planeDim p) → ℂ) :=
  (gradedPi b e).toLinearMap ∘ₗ (blockCoord b N).toLinearMap ∘ₗ padRes hM

theorem gradedProjection_comp_gradedEmbedding (b : ℕ)
    (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) {M : ℕ} (hM : b * N ≤ M) :
    gradedProjection b e hM ∘ₗ gradedEmbedding b e hM = LinearMap.id := by
  refine LinearMap.ext fun w => ?_
  simp [gradedProjection, gradedEmbedding, padRes_padExt_apply]

theorem toLin'_pad_blockMatrix_graded (b : ℕ) (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p)))
    {M : ℕ} (hM : b * N ≤ M) (F : Module.End ℂ (Monomial → Fin s × Fin (planeDim p) → ℂ)) :
    toLin' (pad M (blockMatrix b N (Matrix.diagonal fun _ => gradedMatrix ℂ e F))) =
      gradedEmbedding b e hM ∘ₗ piMap b F ∘ₗ gradedProjection b e hM := by
  rw [toLin'_pad hM, toLin'_blockMatrix_diagonal, toLin'_gradedMatrix]
  refine LinearMap.ext fun w => ?_
  simp only [gradedEmbedding, gradedProjection, LinearMap.coe_comp, Function.comp_apply]
  congr 2

theorem finrank_ker_shift_le (γ μ : ℂ) :
    finrank ℂ ↥(LinearMap.ker (toLin' (blockIndexDiagonal ℂ p s) + algebraMap ℂ _ γ -
      algebraMap ℂ _ μ)) ≤ planeDim p := by
  have e : toLin' (blockIndexDiagonal ℂ p s) + algebraMap ℂ _ γ - algebraMap ℂ _ μ =
      toLin' (blockIndexDiagonal ℂ p s) - algebraMap ℂ _ (μ - γ) := by
    rw [map_sub]
    abel
  rw [e]
  exact finrank_ker_blockIndexDiagonal_le (μ - γ)

theorem shifted_graded_bound (hs : s = 2 * h) (h2 : 2 ≤ h) (hsp : s < p)
    (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) (b : ℕ) (hb : 1 ≤ b) (γ₀ γ₁ γ₂ : ℂ)
    {M : ℕ} (hM : b * N ≤ M) (T' X' Y' : Matrix (Fin M) (Fin M) ℂ) (h₁ : T' * X' = X' * T')
    (h₂ : T' * Y' = Y' * T') (r : ℕ)
    (hrT : (pad M (blockMatrix b N (Matrix.diagonal fun _ => gradedMatrix ℂ e
      (diagMap (toLin' (blockIndexDiagonal ℂ p s)) + algebraMap ℂ _ γ₀))) - T').rank ≤ r)
    (hrX : (pad M (blockMatrix b N (Matrix.diagonal fun _ => gradedMatrix ℂ e
      (algebraMap ℂ _ γ₁ + shiftX (gradedBlocks ℂ p s h)))) - X').rank ≤ r)
    (hrY : (pad M (blockMatrix b N (Matrix.diagonal fun _ => gradedMatrix ℂ e
      (algebraMap ℂ _ γ₂ + shiftY (gradedBlocks ℂ p s h)))) - Y').rank ≤ r) :
    ((s * planeDim p : ℕ) : ℝ) / 4 - b * (planeDim p : ℕ) / 2 - b * (3 * 0) ≤
      (5 * r : ℕ) * (54.5 + 144 * (6 * (9 * 39600 ^ 2))) := by
  set j := gradedEmbedding b e hM with hj
  set q := gradedProjection b e hM with hq
  have hqj : q ∘ₗ j = LinearMap.id := gradedProjection_comp_gradedEmbedding b e hM
  have hB0 : gradedBlocks ℂ p s h 0 = 1 := by
    show toLin' (ratBlocks ℂ p s h 0) = 1
    rw [ratBlocks_zero, Matrix.toLin'_one]
    rfl
  set A' := toLin' (blockIndexDiagonal ℂ p s) + algebraMap ℂ _ γ₀ with hA'
  have hdiag : diagMap (toLin' (blockIndexDiagonal ℂ p s)) + algebraMap ℂ _ γ₀ = diagMap A' := by
    ext w t a
    simp [hA', Module.algebraMap_end_apply]
  have hT : toLin' (pad M (blockMatrix b N (Matrix.diagonal fun _ => gradedMatrix ℂ e
      (diagMap (toLin' (blockIndexDiagonal ℂ p s)) + algebraMap ℂ _ γ₀)))) ∘ₗ j =
      j ∘ₗ piMap b (diagMap A') := by
    rw [toLin'_pad_blockMatrix_graded b e hM, hdiag]
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply]
    rw [show q (j w) = w from LinearMap.congr_fun hqj w]
  have hnil : ∀ (γ : ℂ) (L : Module.End ℂ (Monomial → Fin s × Fin (planeDim p) → ℂ)),
      L ^ 5 = 0 → aeval (toLin' (pad M (blockMatrix b N (Matrix.diagonal fun _ =>
        gradedMatrix ℂ e (algebraMap ℂ _ γ + L))))) (nilpotentPart γ) = j ∘ₗ piMap b L ∘ₗ q := by
    intro γ L hL
    obtain ⟨ψ, hψ⟩ := X_dvd_nilpotentPart γ
    rw [toLin'_pad_blockMatrix_graded b e hM, hψ, aeval_conj_X_mul j q hqj, ← hψ, aeval_piMap,
      aeval_nilpotentPart γ L hL]
  have hcomm : ∀ P Q : Matrix (Fin M) (Fin M) ℂ, P * Q = Q * P →
      toLin' P * toLin' Q = toLin' Q * toLin' P := by
    intro P Q hPQ
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul, hPQ]
  have hrk : ∀ P Q : Matrix (Fin M) (Fin M) ℂ, (P - Q).rank ≤ r →
      rk (toLin' Q - toLin' P) ≤ r := by
    intro P Q hPQ
    rw [rk_sub_comm]
    have e : toLin' P - toLin' Q = toLin' (P - Q) := (map_sub _ _ _).symm
    rw [e]
    exact hPQ
  have hX := hnil γ₁ _ (shiftX_pow_five (gradedBlocks ℂ p s h))
  have hY := hnil γ₂ _ (shiftY_pow_five (gradedBlocks ℂ p s h))
  have key := graded_shift_bound b hb j q hqj A' (gradedBlocks ℂ p s h) hB0 (6 * (9 * 39600 ^ 2))
    (3 * 0) (by positivity) (fun W => ratBlocks_hypothesis hs (by omega) hsp W) (planeDim p)
    (finrank_ker_shift_le γ₀) _ hT (toLin' T') (aeval (toLin' X') (nilpotentPart γ₁))
    (aeval (toLin' Y') (nilpotentPart γ₂))
    (aeval_mul_comm_of_mul_comm (toLin' X') (toLin' T') (hcomm _ _ h₁).symm _).symm
    (aeval_mul_comm_of_mul_comm (toLin' Y') (toLin' T') (hcomm _ _ h₂).symm _).symm (5 * r)
    ((hrk _ _ hrT).trans (by omega))
    (by
      rw [← hX]
      exact (rk_aeval_sub_aeval_le _ _ _).trans
        (Nat.mul_le_mul (natDegree_nilpotentPart γ₁) (hrk _ _ hrX)))
    (by
      rw [← hY]
      exact (rk_aeval_sub_aeval_le _ _ _).trans
        (Nat.mul_le_mul (natDegree_nilpotentPart γ₂) (hrk _ _ hrY)))
  have hd : finrank ℂ (Fin s × Fin (planeDim p) → ℂ) = s * planeDim p := by simp
  rw [hd] at key
  exact_mod_cast key

end

end B0174
