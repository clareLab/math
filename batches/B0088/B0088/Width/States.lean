module

public import B0088.Width.Basic

@[expose] public section

namespace B0088

open Matrix Finset Real

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

noncomputable def invariantState (f : G → ℝ) : Matrix G G ℝ :=
  Matrix.of fun a b => (Fintype.card G : ℝ)⁻¹ * f (a⁻¹ * b)

noncomputable def symmetrizedTranslation (s : G) : Matrix G G ℝ :=
  Matrix.of fun a b => ((if b = a * s then 1 else 0) + (if a = b * s then 1 else 0)) / 2

omit [DecidableEq G] in
theorem card_pos_real : (0 : ℝ) < Fintype.card G := by
  exact_mod_cast Fintype.card_pos

omit [Fintype G] in
theorem symmetrizedTranslation_apply (s a b : G) :
    symmetrizedTranslation s a b =
      ((if b = a * s then 1 else 0) + (if b = a * s⁻¹ then 1 else 0)) / 2 := by
  have h : (a = b * s) = (b = a * s⁻¹) :=
    propext ⟨fun h => by rw [h, mul_inv_cancel_right], fun h => by rw [h, inv_mul_cancel_right]⟩
  simp only [symmetrizedTranslation, of_apply, h]

theorem trace_symmetrizedTranslation_mul {f : G → ℝ} (hf : ∀ g, f g⁻¹ = f g) (s : G) :
    trace (symmetrizedTranslation s * invariantState f) = f s := by
  have hN := (card_pos_real (G := G)).ne'
  have key : ∀ a b, symmetrizedTranslation s a b * invariantState f b a =
      (if b = a * s then (2 * (Fintype.card G : ℝ))⁻¹ * f s else 0) +
        (if b = a * s⁻¹ then (2 * (Fintype.card G : ℝ))⁻¹ * f s else 0) := by
    intro a b
    rw [symmetrizedTranslation_apply]
    simp only [invariantState, of_apply]
    by_cases h1 : b = a * s <;> by_cases h2 : b = a * s⁻¹
    · subst h1
      simp only [ite_true, h2]
      simp only [_root_.mul_inv_rev, inv_mul_cancel_right, hf]
      ring
    · subst h1
      simp only [ite_true, h2, ite_false]
      simp only [_root_.mul_inv_rev, inv_mul_cancel_right, hf]
      ring
    · subst h2
      simp only [h1, ite_false, ite_true]
      simp only [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
      ring
    · simp only [h1, h2, ite_false]
      ring
  simp only [trace, Matrix.diag, Matrix.mul_apply, key, sum_add_distrib, sum_ite_eq', mem_univ,
    ite_true, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem isSelfAdjointContraction_symmetrizedTranslation (s : G) :
    IsSelfAdjointContraction (symmetrizedTranslation s) := by
  refine ⟨fun a b => ?_, fun v => ?_⟩
  · simp only [symmetrizedTranslation, of_apply]
    ring
  · have hrow : ∀ a, ∑ b, symmetrizedTranslation s a b * v b = (v (a * s) + v (a * s⁻¹)) / 2 := by
      intro a
      simp only [symmetrizedTranslation_apply, add_div, add_mul, sum_add_distrib]
      simp only [ite_div, ite_mul, zero_div, zero_mul, one_div, sum_ite_eq', mem_univ, ite_true]
      ring
    simp only [hrow]
    have e1 : ∑ a, v (a * s) ^ 2 = ∑ a, v a ^ 2 :=
      Equiv.sum_comp (Equiv.mulRight s) (fun a => v a ^ 2)
    have e2 : ∑ a, v (a * s⁻¹) ^ 2 = ∑ a, v a ^ 2 :=
      Equiv.sum_comp (Equiv.mulRight s⁻¹) (fun a => v a ^ 2)
    calc ∑ a, ((v (a * s) + v (a * s⁻¹)) / 2) ^ 2
        ≤ ∑ a, (v (a * s) ^ 2 + v (a * s⁻¹) ^ 2) / 2 :=
          sum_le_sum fun a _ => by nlinarith [sq_nonneg (v (a * s) - v (a * s⁻¹))]
      _ = ∑ a, v a ^ 2 := by
          rw [← sum_div, sum_add_distrib, e1, e2]
          ring

omit [DecidableEq G] in
theorem invariantState_mul_exp (f : G → ℝ) (t : ℝ) (d : G → ℝ) :
    invariantState (fun g => f g * Real.exp (-(t * d g))) =
      invariantState f ⊙ gaussianKernel t d := by
  ext a b
  simp only [invariantState, gaussianKernel, of_apply, hadamard_apply]
  ring

omit [DecidableEq G] in
theorem isDensityMatrix_invariantState_one :
    IsDensityMatrix (invariantState (fun _ : G => (1 : ℝ))) := by
  have hN := card_pos_real (G := G)
  refine ⟨?_, ?_⟩
  · have h := (posSemidef_vecMulVec_self_star (1 : G → ℝ)).smul (inv_nonneg.mpr hN.le)
    convert h using 1
    ext a b
    simp [invariantState]
  · simp only [trace, Matrix.diag, invariantState, of_apply, mul_one, sum_const, card_univ,
      nsmul_eq_mul]
    field_simp

omit [Group G] [Fintype G] [DecidableEq G] in
theorem uniformMean_matrix_apply {n : ℕ} (M : (Fin n → Bool) → Matrix G G ℝ) (a b : G) :
    uniformMean M a b = uniformMean fun σ => M σ a b := by
  simp only [uniformMean, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

noncomputable def kernelProduct {m : ℕ} (d : (Fin m → Bool) → G → ℝ) (τ : ℕ → ℝ) :
    ℕ → G → ℝ
  | 0 => fun _ => 1
  | J + 1 => fun g =>
      kernelProduct d τ J g * uniformMean (fun σ => Real.exp (-(τ J * d σ g)))

section KernelProduct

variable {m : ℕ} {d : (Fin m → Bool) → G → ℝ} {τ : ℕ → ℝ}

omit [Fintype G] [DecidableEq G] in
theorem kernelProduct_symm (hd : ∀ σ, IsNegativeType (d σ)) (J : ℕ) (g : G) :
    kernelProduct d τ J g⁻¹ = kernelProduct d τ J g := by
  induction J with
  | zero => rfl
  | succ J ih =>
    simp only [kernelProduct, ih, (hd _).2.1]

omit [DecidableEq G] in
theorem invariantState_kernelProduct_succ (J : ℕ) :
    invariantState (kernelProduct d τ (J + 1)) =
      uniformMean fun σ => invariantState (kernelProduct d τ J) ⊙ gaussianKernel (τ J) (d σ) := by
  ext a b
  rw [uniformMean_matrix_apply]
  simp only [invariantState, kernelProduct, gaussianKernel, of_apply, hadamard_apply]
  rw [uniformMean_mul_left]
  ring

omit [DecidableEq G] in
theorem isDensityMatrix_kernelProduct (hd : ∀ σ, IsNegativeType (d σ)) (hτ : ∀ J, 0 ≤ τ J)
    (J : ℕ) : IsDensityMatrix (invariantState (kernelProduct d τ J)) := by
  induction J with
  | zero => exact isDensityMatrix_invariantState_one
  | succ J ih =>
    rw [invariantState_kernelProduct_succ]
    exact isDensityMatrix_uniformMean fun σ =>
      ih.hadamard ((hd σ).2.2 (τ J) (hτ J)) (gaussianKernel_diag (hd σ).1 (τ J))

omit [Group G] [Fintype G] [DecidableEq G] in
theorem kernelProduct_ge (hτ : ∀ J, 0 ≤ τ J) {g : G} {B : ℝ} (hB : ∀ σ, d σ g ≤ B) (J : ℕ) :
    Real.exp (-(B * ∑ j ∈ range J, τ j)) ≤ kernelProduct d τ J g := by
  induction J with
  | zero => simp [kernelProduct]
  | succ J ih =>
    simp only [kernelProduct, sum_range_succ, mul_add, neg_add, Real.exp_add]
    have h1 : Real.exp (-(B * τ J)) ≤ uniformMean (fun σ => Real.exp (-(τ J * d σ g))) := by
      rw [← uniformMean_const (n := m) (Real.exp (-(B * τ J)))]
      refine uniformMean_le fun σ => Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left (hB σ) (hτ J)]
    exact mul_le_mul ih h1 (Real.exp_pos _).le ((Real.exp_pos _).le.trans ih)

theorem sum_sq_bias_scale_le (hd : ∀ σ, IsNegativeType (d σ)) (hτ : ∀ J, 0 ≤ τ J)
    (s : Fin m → G) (I : Finset (Fin m)) (J : ℕ) :
    ∑ i ∈ I, (uniformMean fun σ => rademacher (σ i) *
        (kernelProduct d τ J (s i) * Real.exp (-(τ J * d σ (s i))))) ^ 2 ≤
      4 * (vonNeumannEntropy (invariantState (kernelProduct d τ (J + 1))) -
        vonNeumannEntropy (invariantState (kernelProduct d τ J))) := by
  set ρ : (Fin m → Bool) → Matrix G G ℝ :=
    fun σ => invariantState (kernelProduct d τ J) ⊙ gaussianKernel (τ J) (d σ) with hρdef
  have hJ := isDensityMatrix_kernelProduct hd hτ J
  have hρ : ∀ σ, IsDensityMatrix (ρ σ) := fun σ =>
    hJ.hadamard ((hd σ).2.2 (τ J) (hτ J)) (gaussianKernel_diag (hd σ).1 (τ J))
  set O : Fin m → Matrix G G ℝ :=
    fun i => if i ∈ I then symmetrizedTranslation (s i) else 0 with hOdef
  have hO : ∀ i, IsSelfAdjointContraction (O i) := by
    intro i
    by_cases hi : i ∈ I
    · simp only [hOdef, hi, ite_true]
      exact isSelfAdjointContraction_symmetrizedTranslation _
    · simp only [hOdef, hi, ite_false]
      refine ⟨fun _ _ => rfl, fun v => ?_⟩
      calc ∑ a, (∑ b, (0 : Matrix G G ℝ) a b * v b) ^ 2 = 0 := by simp
        _ ≤ _ := sum_nonneg fun a _ => sq_nonneg _
  have hgap := sum_sq_bias_le_entropy_gap m ρ hρ O hO
  have htr : ∀ i σ, trace (O i * ρ σ) = if i ∈ I then
      kernelProduct d τ J (s i) * Real.exp (-(τ J * d σ (s i))) else 0 := by
    intro i σ
    by_cases hi : i ∈ I
    · simp only [hOdef, hi, ite_true, hρdef]
      rw [← invariantState_mul_exp]
      exact trace_symmetrizedTranslation_mul (fun g => by
        simp only [kernelProduct_symm hd, (hd σ).2.1]) (s i)
    · simp [hOdef, hi]
  have hL : ∑ i ∈ I, (uniformMean fun σ => rademacher (σ i) *
        (kernelProduct d τ J (s i) * Real.exp (-(τ J * d σ (s i))))) ^ 2 =
      ∑ i, (uniformMean fun σ => rademacher (σ i) * trace (O i * ρ σ)) ^ 2 := by
    rw [← sum_ite_mem_eq]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · simp only [hi, ite_true, htr]
    · simp only [hi, ite_false, htr, mul_zero]
      rw [uniformMean_const]
      ring
  have hS : vonNeumannEntropy (invariantState (kernelProduct d τ J)) ≤
      uniformMean fun σ => vonNeumannEntropy (ρ σ) := by
    rw [← uniformMean_const (n := m) (vonNeumannEntropy _)]
    exact uniformMean_le fun σ =>
      vonNeumannEntropy_le_hadamard hJ ((hd σ).2.2 (τ J) (hτ J))
        (gaussianKernel_diag (hd σ).1 (τ J))
  rw [hL]
  have hE : uniformMean ρ = invariantState (kernelProduct d τ (J + 1)) :=
    (invariantState_kernelProduct_succ J).symm
  rw [hE] at hgap
  linarith

end KernelProduct

end B0088
