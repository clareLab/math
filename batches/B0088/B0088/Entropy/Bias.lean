module

public import B0088.Entropy.SchurMultiplier

@[expose] public section

namespace B0088

open Matrix Finset Real

def rademacher : Bool → ℝ
  | true => 1
  | false => -1

@[simp] theorem rademacher_true : rademacher true = 1 := rfl

@[simp] theorem rademacher_false : rademacher false = -1 := rfl

theorem abs_rademacher (b : Bool) : |rademacher b| = 1 := by cases b <;> simp

noncomputable def uniformMean {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : (Fin n → Bool) → M) : M :=
  ((2 : ℝ) ^ n)⁻¹ • ∑ σ, F σ

section Mean

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem uniformMean_succ (F : (Fin (n + 1) → Bool) → M) :
    uniformMean F = (2 : ℝ)⁻¹ • uniformMean (fun σ => F (Fin.cons true σ)) +
      (2 : ℝ)⁻¹ • uniformMean (fun σ => F (Fin.cons false σ)) := by
  have hs : ∑ σ, F σ = ∑ σ, F (Fin.cons true σ) + ∑ σ, F (Fin.cons false σ) :=
    calc ∑ σ, F σ = ∑ p : Bool × (Fin n → Bool), F (Fin.cons p.1 p.2) :=
          ((Fin.consEquiv fun _ => Bool).sum_comp F).symm
      _ = ∑ b, ∑ σ, F (Fin.cons b σ) := Fintype.sum_prod_type _
      _ = _ := Fintype.sum_bool _
  simp only [uniformMean, hs, smul_add, smul_smul, pow_succ, mul_inv]
  rw [mul_comm ((2 : ℝ)⁻¹)]

theorem uniformMean_add (F G : (Fin n → Bool) → M) :
    uniformMean (fun σ => F σ + G σ) = uniformMean F + uniformMean G := by
  simp only [uniformMean, sum_add_distrib, smul_add]

theorem uniformMean_smul (c : ℝ) (F : (Fin n → Bool) → M) :
    uniformMean (fun σ => c • F σ) = c • uniformMean F := by
  rw [uniformMean, uniformMean, ← smul_sum, smul_comm]

theorem uniformMean_neg (F : (Fin n → Bool) → M) :
    uniformMean (fun σ => -F σ) = -uniformMean F := by
  simp only [uniformMean, sum_neg_distrib, smul_neg]

end Mean

theorem uniformMean_le {n : ℕ} {F G : (Fin n → Bool) → ℝ} (h : ∀ σ, F σ ≤ G σ) :
    uniformMean F ≤ uniformMean G := by
  simp only [uniformMean, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => h σ) (by positivity)

theorem uniformMean_const {n : ℕ} (c : ℝ) : uniformMean (fun _ : Fin n → Bool => c) = c := by
  simp only [uniformMean, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem trace_mul_uniformMean {n : ℕ} (O : Matrix ι ι ℝ) (ρ : (Fin n → Bool) → Matrix ι ι ℝ) :
    uniformMean (fun σ => trace (O * ρ σ)) = trace (O * uniformMean ρ) := by
  simp only [uniformMean, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum]

omit [DecidableEq ι] in
theorem isDensityMatrix_uniformMean {n : ℕ} {ρ : (Fin n → Bool) → Matrix ι ι ℝ}
    (hρ : ∀ σ, IsDensityMatrix (ρ σ)) : IsDensityMatrix (uniformMean ρ) := by
  refine ⟨(Matrix.posSemidef_sum univ fun σ _ => (hρ σ).1).smul (by positivity), ?_⟩
  have h : ∑ σ, trace (ρ σ) = ((2 : ℝ) ^ n)⁻¹⁻¹ := by
    rw [sum_congr rfl fun σ _ => (hρ σ).2, inv_inv]
    simp
  rw [uniformMean, trace_smul, trace_sum, h, smul_eq_mul,
    mul_inv_cancel₀ (by positivity)]

theorem sum_sq_bias_le_entropy_gap_of_adapted : ∀ (n : ℕ) (ρ : (Fin n → Bool) → Matrix ι ι ℝ),
    (∀ σ, IsDensityMatrix (ρ σ)) → ∀ O : Fin n → (Fin n → Bool) → Matrix ι ι ℝ,
    (∀ k σ, IsSelfAdjointContraction (O k σ)) →
    (∀ k σ σ', (∀ j, j < k → σ j = σ' j) → O k σ = O k σ') →
    ∑ k, (uniformMean fun σ => rademacher (σ k) * trace (O k σ * ρ σ)) ^ 2 ≤
      4 * (vonNeumannEntropy (uniformMean ρ) - uniformMean fun σ => vonNeumannEntropy (ρ σ))
  | 0, ρ, _, _, _, _ => by simp [uniformMean]
  | n + 1, ρ, hρ, O, hO, hdep => by
    have hdepT : ∀ (b : Bool) (k : Fin n) (σ σ' : Fin n → Bool), (∀ j, j < k → σ j = σ' j) →
        O k.succ (Fin.cons b σ) = O k.succ (Fin.cons b σ') := by
      intro b k σ σ' h
      apply hdep
      intro j hj
      induction j using Fin.cases with
      | zero => rfl
      | succ j' =>
        simp only [Fin.cons_succ]
        exact h j' (Fin.succ_lt_succ_iff.mp hj)
    have ihT := sum_sq_bias_le_entropy_gap_of_adapted n (fun σ => ρ (Fin.cons true σ))
      (fun σ => hρ _) (fun k σ => O k.succ (Fin.cons true σ)) (fun k σ => hO _ _) (hdepT true)
    have ihF := sum_sq_bias_le_entropy_gap_of_adapted n (fun σ => ρ (Fin.cons false σ))
      (fun σ => hρ _) (fun k σ => O k.succ (Fin.cons false σ)) (fun k σ => hO _ _) (hdepT false)
    beta_reduce at ihT ihF
    set O₀ := O 0 (fun _ => true)
    have hO0 : ∀ σ, O 0 σ = O₀ := fun σ =>
      hdep 0 σ _ fun j hj => absurd hj (Fin.not_lt_zero j)
    have hP : IsDensityMatrix (uniformMean fun σ => ρ (Fin.cons true σ)) :=
      isDensityMatrix_uniformMean fun σ => hρ _
    have hQ : IsDensityMatrix (uniformMean fun σ => ρ (Fin.cons false σ)) :=
      isDensityMatrix_uniformMean fun σ => hρ _
    have hmid := entropy_midpoint_ge hP hQ (hO 0 (fun _ => true))
    have h0 : (uniformMean fun σ : Fin (n + 1) → Bool =>
        rademacher (σ 0) * trace (O 0 σ * ρ σ)) =
        2⁻¹ * trace (O₀ * ((uniformMean fun σ => ρ (Fin.cons true σ)) -
          uniformMean fun σ => ρ (Fin.cons false σ))) := by
      simp only [hO0]
      rw [uniformMean_succ]
      simp only [Fin.cons_zero, rademacher_true, rademacher_false, one_mul, neg_one_mul,
        smul_eq_mul, uniformMean_neg, trace_mul_uniformMean, Matrix.mul_sub, trace_sub]
      ring
    have hs : ∀ k : Fin n,
        (uniformMean fun σ : Fin (n + 1) → Bool => rademacher (σ k.succ) *
          trace (O k.succ σ * ρ σ)) =
        2⁻¹ * (uniformMean fun σ => rademacher (σ k) *
          trace (O k.succ (Fin.cons true σ) * ρ (Fin.cons true σ))) +
        2⁻¹ * (uniformMean fun σ => rademacher (σ k) *
          trace (O k.succ (Fin.cons false σ) * ρ (Fin.cons false σ))) := by
      intro k
      rw [uniformMean_succ]
      simp only [Fin.cons_succ, smul_eq_mul]
    have hS : (uniformMean fun σ : Fin (n + 1) → Bool => vonNeumannEntropy (ρ σ)) =
        2⁻¹ * (uniformMean fun σ => vonNeumannEntropy (ρ (Fin.cons true σ))) +
        2⁻¹ * (uniformMean fun σ => vonNeumannEntropy (ρ (Fin.cons false σ))) := by
      rw [uniformMean_succ]
      simp only [smul_eq_mul]
    have hk : ∑ k : Fin n,
        (2⁻¹ * (uniformMean fun σ => rademacher (σ k) *
          trace (O k.succ (Fin.cons true σ) * ρ (Fin.cons true σ))) +
        2⁻¹ * (uniformMean fun σ => rademacher (σ k) *
          trace (O k.succ (Fin.cons false σ) * ρ (Fin.cons false σ)))) ^ 2 ≤
        2⁻¹ * ∑ k : Fin n, (uniformMean fun σ => rademacher (σ k) *
          trace (O k.succ (Fin.cons true σ) * ρ (Fin.cons true σ))) ^ 2 +
        2⁻¹ * ∑ k : Fin n, (uniformMean fun σ => rademacher (σ k) *
          trace (O k.succ (Fin.cons false σ) * ρ (Fin.cons false σ))) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      nlinarith [sq_nonneg ((uniformMean fun σ => rademacher (σ k) *
        trace (O k.succ (Fin.cons true σ) * ρ (Fin.cons true σ))) -
        (uniformMean fun σ => rademacher (σ k) *
          trace (O k.succ (Fin.cons false σ) * ρ (Fin.cons false σ))))]
    rw [Fin.sum_univ_succ, h0]
    simp only [hs]
    rw [hS, uniformMean_succ ρ]
    linarith [hk, ihT, ihF, hmid]

theorem sum_sq_bias_le_entropy_gap (n : ℕ) (ρ : (Fin n → Bool) → Matrix ι ι ℝ)
    (hρ : ∀ σ, IsDensityMatrix (ρ σ)) (O : Fin n → Matrix ι ι ℝ)
    (hO : ∀ k, IsSelfAdjointContraction (O k)) :
    ∑ k, (uniformMean fun σ => rademacher (σ k) * trace (O k * ρ σ)) ^ 2 ≤
      4 * (vonNeumannEntropy (uniformMean ρ) - uniformMean fun σ => vonNeumannEntropy (ρ σ)) :=
  sum_sq_bias_le_entropy_gap_of_adapted n ρ hρ (fun k _ => O k) (fun k _ => hO k)
    fun _ _ _ _ => rfl

end B0088
