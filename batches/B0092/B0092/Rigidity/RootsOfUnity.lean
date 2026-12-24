module

public import B0092.Rigidity.Lattice
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace B0092

open Finset NumberField B0034 B0034.Statements

theorem norm_add_sq_le (a b : ℂ) {τ : ℝ} (hτ : 0 < τ) :
    ‖a + b‖ ^ 2 ≤ (1 + τ) * ‖a‖ ^ 2 + (1 + 1 / τ) * ‖b‖ ^ 2 := by
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have h3 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h4 : 2 * ‖a‖ * ‖b‖ ≤ τ * ‖a‖ ^ 2 + ‖b‖ ^ 2 / τ := by
    rw [← sub_nonneg]
    have e : τ * ‖a‖ ^ 2 + ‖b‖ ^ 2 / τ - 2 * ‖a‖ * ‖b‖ = (τ * ‖a‖ - ‖b‖) ^ 2 / τ := by
      field_simp
      ring
    rw [e]
    positivity
  have e : (1 + 1 / τ) * ‖b‖ ^ 2 = ‖b‖ ^ 2 + ‖b‖ ^ 2 / τ := by ring
  nlinarith

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem meanSqNorm_add_le (z w : (K →+* ℂ) → ℂ) {τ : ℝ} (hτ : 0 < τ) :
    meanSqNorm (z + w) ≤ (1 + τ) * meanSqNorm z + (1 + 1 / τ) * meanSqNorm w := by
  unfold meanSqNorm
  rw [mul_div_assoc', mul_div_assoc', ← add_div,
    div_le_div_iff_of_pos_right finrank_pos_real, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun σ _ => norm_add_sq_le (z σ) (w σ) hτ

theorem meanSqNorm_neg (z : (K →+* ℂ) → ℂ) : meanSqNorm (-z) = meanSqNorm z := by
  unfold meanSqNorm
  simp

theorem meanSqNorm_sub_comm (z w : (K →+* ℂ) → ℂ) : meanSqNorm (z - w) = meanSqNorm (w - z) := by
  rw [← neg_sub, meanSqNorm_neg]

theorem meanSqNorm_sub_le_two (z w : (K →+* ℂ) → ℂ) :
    meanSqNorm (z - w) ≤ 2 * meanSqNorm z + 2 * meanSqNorm w := by
  have h := meanSqNorm_add_le z (-w) one_pos
  rw [meanSqNorm_neg, ← sub_eq_add_neg] at h
  linarith

theorem meanSqNorm_embedding_of_pow_eq_one {x : K} {k : ℕ} (hk : 0 < k) (hx : x ^ k = 1) :
    meanSqNorm (canonicalEmbedding K x) = 1 := by
  have hσ : ∀ σ : K →+* ℂ, ‖σ x‖ = 1 := fun σ => by
    have h : ‖σ x‖ ^ k = 1 := by rw [← norm_pow, ← map_pow, hx, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').mp h
  unfold meanSqNorm
  simp only [canonicalEmbedding.apply_at, hσ, one_pow, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  rw [card_embeddings_real, div_self finrank_pos_real.ne']

theorem exists_root_of_unity_row {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hgap : ∀ a : 𝓞 K, a ≠ 0 → meanSqNorm (canonicalEmbedding K (a : K)) < 1 + γ →
      ∃ k : ℕ, 0 < k ∧ (a : K) ^ k = 1)
    (u : Fin n → (K →+* ℂ) → ℂ) (ρ : Fin n → 𝓞 K)
    (hnorm : ∑ j, meanSqNorm (u j) ≤ 1) (hlow : 1 / 2 ≤ ∑ j, meanSqNorm (u j))
    (hclose : ∑ j, meanSqNorm (u j - canonicalEmbedding K (ρ j : K)) ≤ (γ / 4) ^ 2) :
    ∃ j₀, (∀ j, j ≠ j₀ → ρ j = 0) ∧ (∃ k : ℕ, 0 < k ∧ (ρ j₀ : K) ^ k = 1) ∧
      1 / 2 < meanSqNorm (u j₀) := by
  classical
  set τ := γ / 4 with hτdef
  have hτ : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 4 := by rw [hτdef]; linarith
  set v : Fin n → (K →+* ℂ) → ℂ := fun j => canonicalEmbedding K (ρ j : K)
  have hsplit : ∀ j, meanSqNorm (v j) ≤
      (1 + τ) * meanSqNorm (u j) + (1 + 1 / τ) * meanSqNorm (u j - v j) := by
    intro j
    have h := meanSqNorm_add_le (u j) (v j - u j) hτ
    rw [add_sub_cancel, meanSqNorm_sub_comm] at h
    exact h
  have hclose' : ∀ j, meanSqNorm (u j - v j) ≤ τ ^ 2 := fun j =>
    (single_le_sum (f := fun j => meanSqNorm (u j - v j)) (fun _ _ => meanSqNorm_nonneg _)
      (mem_univ j)).trans hclose
  have hsum : ∑ j, meanSqNorm (v j) ≤ (1 + τ) ^ 2 := by
    have h := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => hsplit j
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
    have e : (1 + 1 / τ) * τ ^ 2 = τ + τ ^ 2 := by field_simp; ring
    have h1 : (1 + 1 / τ) * ∑ j, meanSqNorm (u j - v j) ≤ (1 + 1 / τ) * τ ^ 2 :=
      mul_le_mul_of_nonneg_left hclose (by positivity)
    nlinarith
  have hone : ∀ j, ρ j ≠ 0 → 1 ≤ meanSqNorm (v j) := fun j hj => one_le_meanSqNorm (ρ j) hj
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ρ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h : ∀ j, u j - canonicalEmbedding K (ρ j : K) = u j := fun j => by
      rw [hall j]
      simp
    simp only [h] at hclose
    nlinarith
  have hv0 : ∀ j, j ≠ j₀ → ρ j = 0 := by
    intro j hj
    by_contra hρ
    have h2 : meanSqNorm (v j₀) + meanSqNorm (v j) ≤ ∑ j, meanSqNorm (v j) := by
      rw [← sum_pair (f := fun j => meanSqNorm (v j)) (Ne.symm hj)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => meanSqNorm_nonneg _
    have := hone j₀ hj₀
    have := hone j hρ
    nlinarith
  have hvj₀ : meanSqNorm (v j₀) ≤ (1 + τ) ^ 2 :=
    (single_le_sum (f := fun j => meanSqNorm (v j)) (fun _ _ => meanSqNorm_nonneg _)
      (mem_univ j₀)).trans hsum
  refine ⟨j₀, hv0, hgap (ρ j₀) hj₀ ?_, ?_⟩
  · have : (1 + τ) ^ 2 < 1 + γ := by rw [hτdef]; nlinarith
    exact lt_of_le_of_lt hvj₀ this
  · have h1 := hone j₀ hj₀
    have h2 := hsplit j₀
    have h3 := hclose' j₀
    have h4 : (1 + 1 / τ) * meanSqNorm (u j₀ - v j₀) ≤ (1 + 1 / τ) * τ ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have e : (1 + 1 / τ) * τ ^ 2 = τ + τ ^ 2 := by field_simp; ring
    nlinarith

theorem pow_eq_one_ne_zero {x : K} {k : ℕ} (hk : 0 < k) (hx : x ^ k = 1) : x ≠ 0 := by
  rintro rfl
  rw [zero_pow hk.ne'] at hx
  exact zero_ne_one hx

theorem exists_monomial_of_rows {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hgap : ∀ a : 𝓞 K, a ≠ 0 → meanSqNorm (canonicalEmbedding K (a : K)) < 1 + γ →
      ∃ k : ℕ, 0 < k ∧ (a : K) ^ k = 1)
    (u : Fin n → Fin n → (K →+* ℂ) → ℂ) (ρ : Fin n → Fin n → 𝓞 K) (G : Finset (Fin n))
    (hrow : ∀ i, ∑ j, meanSqNorm (u i j) ≤ 1) (hcol : ∀ j, ∑ i, meanSqNorm (u i j) ≤ 1)
    (hlow : ∀ i ∈ G, 1 / 2 ≤ ∑ j, meanSqNorm (u i j))
    (hclose : ∀ i ∈ G,
      ∑ j, meanSqNorm (u i j - canonicalEmbedding K (ρ i j : K)) ≤ (γ / 4) ^ 2) :
    ∃ P : Matrix (Fin n) (Fin n) K, IsMonomial P ∧
      (∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) ∧
      ∑ i, ∑ j, meanSqNorm (u i j - canonicalEmbedding K (P i j)) ≤
        ∑ i ∈ G, ∑ j, meanSqNorm (u i j - canonicalEmbedding K (ρ i j : K)) + 4 * Gᶜ.card := by
  classical
  have hex : ∀ i : G, ∃ j₀, (∀ j, j ≠ j₀ → ρ i j = 0) ∧
      (∃ k : ℕ, 0 < k ∧ (ρ i j₀ : K) ^ k = 1) ∧ 1 / 2 < meanSqNorm (u i j₀) := fun i =>
    exists_root_of_unity_row hγ hγ1 hgap (u i) (ρ i) (hrow i) (hlow i i.2) (hclose i i.2)
  choose f hf0 hfroot hfbig using hex
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hne' : (a : Fin n) ≠ b := fun h => hne (Subtype.ext h)
    have h2 : meanSqNorm (u a (f a)) + meanSqNorm (u b (f a)) ≤ ∑ i, meanSqNorm (u i (f a)) := by
      rw [← sum_pair (f := fun i => meanSqNorm (u i (f a))) hne']
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => meanSqNorm_nonneg _
    have h3 := hfbig a
    have h4 := hfbig b
    rw [← hab] at h4
    linarith [hcol (f a)]
  set e := Equiv.ofInjective f hinj
  set π : Equiv.Perm (Fin n) := e.extendSubtype
  have hπ : ∀ i (hi : i ∈ G), π i = f ⟨i, hi⟩ := fun i hi => by
    rw [Equiv.extendSubtype_apply_of_mem e i hi]
    rfl
  set P : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
    if j = π i then (if hi : i ∈ G then ((ρ i j : 𝓞 K) : K) else 1) else 0 with hP
  have hPoff : ∀ i j, j ≠ π i → P i j = 0 := fun i j hj => by
    simp [hP, hj]
  have hPon : ∀ i, (∃ k : ℕ, 0 < k ∧ P i (π i) ^ k = 1) := by
    intro i
    by_cases hi : i ∈ G
    · have h := hfroot ⟨i, hi⟩
      simp only [hP, Matrix.of_apply, ↓reduceIte, hi, ↓reduceDIte]
      rw [hπ i hi]
      exact h
    · refine ⟨1, one_pos, ?_⟩
      simp [hP, hi]
  have hPne : ∀ i, P i (π i) ≠ 0 := fun i => by
    obtain ⟨k, hk, h⟩ := hPon i
    exact pow_eq_one_ne_zero hk h
  have hsupp : ∀ i j, P i j ≠ 0 → j = π i := fun i j h => by
    by_contra hj
    exact h (hPoff i j hj)
  refine ⟨P, ⟨fun i => ⟨π i, hPne i, fun j hj => hsupp i j hj⟩,
    fun j => ⟨π.symm j, by simpa using hPne (π.symm j), fun i hi => by
      rw [hsupp i j hi, Equiv.symm_apply_apply]⟩⟩, ?_, ?_⟩
  · intro i j h
    rw [hsupp i j h]
    exact hPon i
  · rw [← sum_add_sum_compl G]
    have hG : ∀ i ∈ G, ∑ j, meanSqNorm (u i j - canonicalEmbedding K (P i j)) =
        ∑ j, meanSqNorm (u i j - canonicalEmbedding K (ρ i j : K)) := by
      intro i hi
      refine sum_congr rfl fun j _ => ?_
      have hPj : P i j = (ρ i j : K) := by
        by_cases hj : j = π i
        · simp [hP, hj, hi]
        · rw [hPoff i j hj, hf0 ⟨i, hi⟩ j (by rw [← hπ i hi]; exact hj)]
          simp
      rw [hPj]
    have hGc : ∀ i ∈ Gᶜ, ∑ j, meanSqNorm (u i j - canonicalEmbedding K (P i j)) ≤ 4 := by
      intro i _
      have h1 : ∀ j, meanSqNorm (canonicalEmbedding K (P i j)) =
          if j = π i then meanSqNorm (canonicalEmbedding K (P i (π i))) else 0 := by
        intro j
        by_cases hj : j = π i
        · subst hj
          simp
        · simp only [hj, ↓reduceIte]
          rw [hPoff i j hj, map_zero]
          unfold meanSqNorm
          simp
      have h2 : ∑ j, meanSqNorm (canonicalEmbedding K (P i j)) = 1 := by
        rw [sum_congr rfl fun j _ => h1 j, sum_ite_eq' univ (π i)]
        simp only [mem_univ, ↓reduceIte]
        obtain ⟨k, hk, h⟩ := hPon i
        exact meanSqNorm_embedding_of_pow_eq_one hk h
      calc ∑ j, meanSqNorm (u i j - canonicalEmbedding K (P i j)) ≤
          ∑ j, (2 * meanSqNorm (u i j) + 2 * meanSqNorm (canonicalEmbedding K (P i j))) :=
            sum_le_sum fun j _ => meanSqNorm_sub_le_two _ _
        _ = 2 * ∑ j, meanSqNorm (u i j) + 2 * ∑ j, meanSqNorm (canonicalEmbedding K (P i j)) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ ≤ 4 := by rw [h2]; linarith [hrow i]
    rw [sum_congr rfl hG]
    have h := sum_le_sum hGc
    rw [sum_const, nsmul_eq_mul] at h
    linarith

end B0092
