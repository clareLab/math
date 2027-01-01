module

public import B0150.Truncation.Diagonal
public import B0077.Choi.ProductTrace
public import B0077.States.Rank

@[expose] public section

namespace B0150

open B0077 Matrix Finset

theorem frobeniusNorm_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℂ) :
    frobeniusNorm (diagonal d) = Real.sqrt (∑ x, ‖d x‖ ^ 2) := by
  unfold frobeniusNorm
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x (fun y _ hy => by rw [diagonal_apply_ne _ (Ne.symm hy)]; simp)
    (fun h => absurd (mem_univ x) h), diagonal_apply_eq]

theorem frobeniusNorm_mul_mul_conjTranspose {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℂ} (hA : A ∈ unitaryGroup κ ℂ) (hB : B ∈ unitaryGroup κ ℂ)
    (X : Matrix κ κ ℂ) : frobeniusNorm (A * X * Bᴴ) = frobeniusNorm X := by
  have hA' : Aᴴ * Aᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    have := mem_unitaryGroup_iff'.mp hA
    rwa [star_eq_conjTranspose] at this
  have hB' : Bᴴ * Bᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    have := mem_unitaryGroup_iff'.mp hB
    rwa [star_eq_conjTranspose] at this
  have h1 : frobeniusNorm (A * X * Bᴴ) ^ 2 = frobeniusNorm X ^ 2 := by
    calc frobeniusNorm (A * X * Bᴴ) ^ 2 = frobeniusNorm (Aᴴᴴ * (X * Bᴴ)) ^ 2 := by
          rw [conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = frobeniusNorm (X * Bᴴ) ^ 2 := frobeniusNorm_sq_conjTranspose_mul hA' _
      _ = frobeniusNorm (Bᴴᴴ * Xᴴ) ^ 2 := by
          rw [← frobeniusNorm_conjTranspose (X * Bᴴ), conjTranspose_mul]
      _ = frobeniusNorm Xᴴ ^ 2 := frobeniusNorm_sq_conjTranspose_mul hB' _
      _ = frobeniusNorm X ^ 2 := by rw [frobeniusNorm_conjTranspose]
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg (A * X * Bᴴ)), h1,
    Real.sqrt_sq (frobeniusNorm_nonneg X)]

theorem productOperator_mul_diagonal_mul {n q : ℕ} (A B : Fin n → Matrix (Fin q) (Fin q) ℂ)
    (d : Fin n → Fin q → ℂ) :
    productOperator (fun i => A i * diagonal (d i) * (B i)ᴴ) =
      productOperator A * diagonal (fun x => ∏ i, d i (x i)) * (productOperator B)ᴴ := by
  rw [conjTranspose_productOperator, ← productOperator_diagonal, productOperator_mul,
    productOperator_mul]

theorem sqrt_sum_sq_eq_frobeniusNorm {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → ℝ) :
    Real.sqrt (∑ k, v k ^ 2) = frobeniusNorm (diagonal fun k => (v k : ℂ)) := by
  rw [frobeniusNorm_diagonal]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem sqrt_sum_norm_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ℂ)
    (f g h : κ → ℝ) (he : ∀ k, ‖e k‖ ≤ f k + g k + h k) :
    Real.sqrt (∑ k, ‖e k‖ ^ 2) ≤
      Real.sqrt (∑ k, f k ^ 2) + Real.sqrt (∑ k, g k ^ 2) + Real.sqrt (∑ k, h k ^ 2) := by
  calc Real.sqrt (∑ k, ‖e k‖ ^ 2) ≤ Real.sqrt (∑ k, (f k + g k + h k) ^ 2) :=
        Real.sqrt_le_sqrt (sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (he k) 2)
    _ = frobeniusNorm (diagonal (fun k => (f k : ℂ)) + diagonal (fun k => (g k : ℂ)) +
          diagonal (fun k => (h k : ℂ))) := by
        rw [sqrt_sum_sq_eq_frobeniusNorm, diagonal_add, diagonal_add]
        congr 2
        funext k
        push_cast
        ring
    _ ≤ frobeniusNorm (diagonal fun k => (f k : ℂ)) + frobeniusNorm (diagonal fun k => (g k : ℂ)) +
          frobeniusNorm (diagonal fun k => (h k : ℂ)) :=
        (frobeniusNorm_add_le _ _).trans (add_le_add_left (frobeniusNorm_add_le _ _) _)
    _ = _ := by rw [← sqrt_sum_sq_eq_frobeniusNorm, ← sqrt_sum_sq_eq_frobeniusNorm,
          ← sqrt_sum_sq_eq_frobeniusNorm]

theorem sqrt_sum_mul_sq {κ : Type*} [Fintype κ] {c : ℝ} (hc : 0 ≤ c) (f : κ → ℝ) :
    Real.sqrt (∑ k, (c * f k) ^ 2) = c * Real.sqrt (∑ k, f k ^ 2) := by
  simp only [mul_pow, ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem exists_productOperator_truncation {n q : ℕ} (hn : 0 < n)
    {A B : Fin n → Matrix (Fin q) (Fin q) ℂ} (hA : ∀ i, A i ∈ unitaryGroup (Fin q) ℂ)
    (hB : ∀ i, B i ∈ unitaryGroup (Fin q) ℂ) {s : Fin n → Fin q → ℝ} (hs : ∀ i k, 0 ≤ s i k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {η : ℝ} (hη : 0 < η) (T₀ : ℝ) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ≤ T₀ + 1 ∧
      ∃ (N : ℕ) (w : Fin N → ℝ) (V : Fin N → Fin n → Matrix (Fin q) (Fin q) ℂ),
        (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j i, V j i ∈ unitaryGroup (Fin q) ℂ) ∧
        frobeniusNorm (productOperator (fun i => A i * diagonal (fun k => (s i k : ℂ)) * (B i)ᴴ) -
          (Real.exp T : ℂ) • ∑ j, (w j : ℂ) • productOperator (V j)) ≤
            n * δ * Real.sqrt (∑ k : Fin n → Fin q, (∏ i, s i (k i)) ^ 2) +
              2 * η * Real.sqrt ((q : ℝ) ^ n) +
              2 * Real.exp (-T₀) * Real.sqrt (∑ k : Fin n → Fin q, (∏ i, s i (k i)) ^ 4) := by
  obtain ⟨T, hT1, hT2, N, w, z, hw0, hw1, hz, hk⟩ :=
    exists_diagonal_truncation hn hs hδ0 hδ1 hη T₀
  have hB' : ∀ i, (B i)ᴴ ∈ unitaryGroup (Fin q) ℂ := fun i => by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    have := mem_unitaryGroup_iff'.mp (hB i)
    rwa [star_eq_conjTranspose] at this
  refine ⟨T, hT1, hT2, N, w, fun j i => A i * diagonal (z j i) * (B i)ᴴ, hw0, hw1,
    fun j i => Submonoid.mul_mem _ (Submonoid.mul_mem _ (hA i)
      (diagonal_mem_unitaryGroup (hz j i))) (hB' i), ?_⟩
  have hd : diagonal (fun k : Fin n → Fin q => ((∏ i, s i (k i) : ℝ) : ℂ) -
      (Real.exp T : ℂ) * ∑ j, (w j : ℂ) * ∏ i, z j i (k i)) =
        diagonal (fun k : Fin n → Fin q => ∏ i, (s i (k i) : ℂ)) -
          (Real.exp T : ℂ) • ∑ j, (w j : ℂ) •
            diagonal (fun k : Fin n → Fin q => ∏ i, z j i (k i)) := by
    ext a b
    by_cases h : a = b
    · subst h
      simp [Matrix.sum_apply, Finset.mul_sum]
    · simp [diagonal_apply_ne _ h, Matrix.sum_apply]
  have hdiff : productOperator (fun i => A i * diagonal (fun k => (s i k : ℂ)) * (B i)ᴴ) -
      (Real.exp T : ℂ) • ∑ j, (w j : ℂ) •
        productOperator (fun i => A i * diagonal (z j i) * (B i)ᴴ) =
        productOperator A * diagonal (fun k : Fin n → Fin q => ((∏ i, s i (k i) : ℝ) : ℂ) -
          (Real.exp T : ℂ) * ∑ j, (w j : ℂ) * ∏ i, z j i (k i)) * (productOperator B)ᴴ := by
    rw [hd]
    simp only [productOperator_mul_diagonal_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  beta_reduce
  rw [hdiff, frobeniusNorm_mul_mul_conjTranspose (productOperator_mem_unitaryGroup hA)
    (productOperator_mem_unitaryGroup hB), frobeniusNorm_diagonal]
  refine (sqrt_sum_norm_sq_le _ (fun k => n * δ * ∏ i, s i (k i)) (fun _ => 2 * η * 1)
    (fun k => 2 * Real.exp (-T₀) * (∏ i, s i (k i)) ^ 2)
    (fun k => (hk k).trans_eq (by ring))).trans (le_of_eq ?_)
  rw [sqrt_sum_mul_sq (mul_nonneg (Nat.cast_nonneg n) hδ0.le),
    sqrt_sum_mul_sq (by linarith : (0 : ℝ) ≤ 2 * η),
    sqrt_sum_mul_sq (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-T₀))]
  have e1 : ∑ _k : Fin n → Fin q, (1 : ℝ) ^ 2 = (q : ℝ) ^ n := by simp
  have e2 : ∀ k : Fin n → Fin q, ((∏ i, s i (k i)) ^ 2) ^ 2 = (∏ i, s i (k i)) ^ 4 :=
    fun k => by ring
  simp only [e1, e2]

end B0150
