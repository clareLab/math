module

public import B0098.Classification.Embedding

@[expose] public section

namespace B0098

open Matrix Statements B0031 B0031.Statements
open scoped ComplexOrder

section Orthonormal

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
theorem sum_smul_vecMulVec_eq_mul (u : κ → ι → ℂ) (μ : κ → ℝ) :
    ∑ k, ((μ k : ℝ) : ℂ) • vecMulVec (u k) (star (u k)) =
      Matrix.of (fun i k => u k i) * diagonal (fun k => (μ k : ℂ)) *
        (Matrix.of fun i k => u k i)ᴴ := by
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, conjTranspose_apply,
    of_apply]
  ring

omit [Fintype κ] in
theorem conjTranspose_mul_of_orthonormal (u : κ → ι → ℂ)
    (hu : ∀ J K, star (u J) ⬝ᵥ u K = if J = K then 1 else 0) :
    (Matrix.of fun i k => u k i)ᴴ * Matrix.of (fun i k => u k i) = 1 := by
  ext J K
  rw [Matrix.mul_apply, Matrix.one_apply, ← hu J K]
  simp only [conjTranspose_apply, of_apply, dotProduct, Pi.star_apply]

end Orthonormal

theorem sum_prod_weight (n : ℕ) :
    ∑ J : Fin n → Fin 4, ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin 4) => if j = 0 then (1 / 2 : ℝ) else 1 / 6)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fin.sum_univ_four]
  norm_num

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n : ℕ} {R : Finset Λ} {r₁ r₂ s : Λ}

theorem marginal_embeddedState (e : Pair → Pair → Word) (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R)
    (hne : r₁ ≠ r₂) (hs : s ∉ R) :
    marginal (copyLabels Λ n) R (Matrix.of (embeddedState n r₁ r₂ s e) *
        (Matrix.of (embeddedState n r₁ r₂ s e))ᴴ) =
      extensionMatrix (pairEmbedding n R r₁ r₂) * pairMarginal e (rhoPow n) *
        (extensionMatrix (pairEmbedding n R r₁ r₂))ᴴ := by
  have hentry : ∀ u u', marginal (copyLabels Λ n) R (Matrix.of (embeddedState n r₁ r₂ s e) *
      (Matrix.of (embeddedState n r₁ r₂ s e))ᴴ) u u' =
      ∑ v, ∑ w, embeddedState n r₁ r₂ s e (join (copyLabels Λ n) R u v) w *
        star (embeddedState n r₁ r₂ s e (join (copyLabels Λ n) R u' v) w) := by
    intro u u'
    simp only [B0098.Statements.marginal, Matrix.mul_apply,
      conjTranspose_apply, of_apply]
  have key := eq_extension_of_support (pairEmbedding_injective (n := n) h₁ h₂ hne)
    (marginal (copyLabels Λ n) R (Matrix.of (embeddedState n r₁ r₂ s e) *
      (Matrix.of (embeddedState n r₁ r₂ s e))ᴴ)) (by
    rintro u u' (hu | hu) <;> rw [hentry] <;>
      refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
    · rw [embeddedState_join_eq_zero e h₁ h₂ hs hu v w, zero_mul]
    · rw [embeddedState_join_eq_zero e h₁ h₂ hs hu v w, star_zero, mul_zero])
  have hsub : (marginal (copyLabels Λ n) R (Matrix.of (embeddedState n r₁ r₂ s e) *
      (Matrix.of (embeddedState n r₁ r₂ s e))ᴴ)).submatrix (pairEmbedding n R r₁ r₂)
        (pairEmbedding n R r₁ r₂) = pairMarginal e (rhoPow n) := by
    ext p p'
    rw [submatrix_apply, hentry, ← Fintype.sum_prod_type']
    change _ = ∑ c : Fin n → Pair, statePow n (fun i => e (p i) (c i)) *
      star (statePow n (fun i => e (p' i) (c i)))
    symm
    refine Fintype.sum_of_injective (outsideEmbedding n R s) (outsideEmbedding_injective hs) _ _
      (fun vw hvw => ?_) (fun q => ?_)
    · rw [embeddedState_outside_eq_zero e h₁ h₂ hs _ hvw, zero_mul]
    · rw [embeddedState_join_embedding e h₁ h₂ hne hs p q,
        embeddedState_join_embedding e h₁ h₂ hne hs p' q]
  rw [hsub] at key
  exact key

noncomputable abbrev witnessBasis (n : ℕ) : Matrix (Fin n → Pair) (Fin n → Fin 4) ℂ :=
  Matrix.of fun p J => uJ J p

theorem conjTranspose_witnessBasis_mul (n : ℕ) : (witnessBasis n)ᴴ * witnessBasis n = 1 :=
  conjTranspose_mul_of_orthonormal uJ uJ_orthonormal

theorem pairMarginal_rhoPow_eq (n : ℕ) :
    pairMarginal cutAB (rhoPow n) = witnessBasis n *
      diagonal (fun J : Fin n → Fin 4 =>
        ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ)) *
      (witnessBasis n)ᴴ := by
  rw [pairMarginal_cutAB_rhoPow, sum_smul_vecMulVec_eq_mul]

theorem marginal_embeddedState_eq_mul (e : Pair → Pair → Word) (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R)
    (hne : r₁ ≠ r₂) (hs : s ∉ R)
    (he : pairMarginal e (rhoPow n) = ∑ J : Fin n → Fin 4,
      ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ) • vecMulVec (uJ J) (star (uJ J))) :
    marginal (copyLabels Λ n) R (Matrix.of (embeddedState n r₁ r₂ s e) *
        (Matrix.of (embeddedState n r₁ r₂ s e))ᴴ) =
      (extensionMatrix (pairEmbedding n R r₁ r₂) * witnessBasis n) *
        diagonal (fun J : Fin n → Fin 4 =>
          ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ)) *
        (extensionMatrix (pairEmbedding n R r₁ r₂) * witnessBasis n)ᴴ := by
  rw [marginal_embeddedState e h₁ h₂ hne hs, he, sum_smul_vecMulVec_eq_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype Λ] in
theorem isometry_extension_mul (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R) (hne : r₁ ≠ r₂) :
    (extensionMatrix (pairEmbedding n R r₁ r₂) * witnessBasis n)ᴴ *
      (extensionMatrix (pairEmbedding n R r₁ r₂) * witnessBasis n) = 1 := by
  rw [conjTranspose_mul, show (witnessBasis n)ᴴ * (extensionMatrix (pairEmbedding n R r₁ r₂))ᴴ *
      (extensionMatrix (pairEmbedding n R r₁ r₂) * witnessBasis n) =
      (witnessBasis n)ᴴ * ((extensionMatrix (pairEmbedding n R r₁ r₂))ᴴ *
        extensionMatrix (pairEmbedding n R r₁ r₂)) * witnessBasis n by
    simp only [Matrix.mul_assoc],
    extensionMatrix_conjTranspose_mul (pairEmbedding_injective h₁ h₂ hne), Matrix.mul_one]
  exact conjTranspose_witnessBasis_mul n

end B0098
