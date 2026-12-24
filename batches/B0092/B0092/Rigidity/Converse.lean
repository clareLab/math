module

public import B0092.Rigidity.Gram
public import B0092.Rigidity.Integral
public import B0034.Height.LowerBound
public import B0034.Matrix.Converse

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements NumberField

variable {n : ℕ}

theorem re_det_unitary_add_le (Q B : Matrix (Fin n) (Fin n) ℂ) (hQ : Q * Qᴴ = 1) {η : ℝ}
    (hη : 0 < η) {m : ℕ} (hm : 1 + 1 / η ≤ m) :
    (1 + (Q + B)ᴴ * (Q + B)).det.re ≤ (2 + η) ^ n * (1 + Bᴴ * B).det.re ^ m := by
  set u : ℝ := 1 / η with hu
  set c : ℝ := (1 + u) / (2 + η) with hc
  set D : Matrix (Fin n) (Fin n) ℂ := Q - (u : ℂ) • B with hDdef
  set G : Matrix (Fin n) (Fin n) ℂ := ((Real.sqrt η : ℝ) : ℂ) • Dᴴ with hG
  have hηu : (η : ℂ) * u = 1 := by
    rw [← Complex.ofReal_mul, hu, mul_one_div_cancel hη.ne', Complex.ofReal_one]
  have hηuu : (η : ℂ) * (u * u) = u := by rw [← mul_assoc, hηu, one_mul]
  have h2c : ((2 + η : ℝ) : ℂ) * c = 1 + u := by
    rw [← Complex.ofReal_mul, hc, mul_div_cancel₀ _ (by linarith : (2 + η) ≠ 0)]
    push_cast
    ring
  have hGG : Gᴴ * G = (η : ℂ) • (D * Dᴴ) := by
    rw [hG, conjTranspose_smul, conjTranspose_conjTranspose, smul_mul_assoc, mul_smul_comm,
      smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hη.le]
  have hD : D * Dᴴ = Q * Qᴴ - (u : ℂ) • (Q * Bᴴ) - (u : ℂ) • (B * Qᴴ) +
      ((u : ℂ) * u) • (B * Bᴴ) := by
    rw [hDdef, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  have hQB : (Q + B) * (Q + B)ᴴ = Q * Qᴴ + Q * Bᴴ + B * Qᴴ + B * Bᴴ := by
    rw [conjTranspose_add]
    noncomm_ring
  have hsum : 1 + ((Q + B)ᴴ)ᴴ * (Q + B)ᴴ + Gᴴ * G =
      ((2 + η : ℝ) : ℂ) • (1 + (c : ℂ) • (B * Bᴴ)) := by
    rw [conjTranspose_conjTranspose, hGG, hQB, hD, hQ]
    simp only [smul_add, smul_sub, smul_smul, hηu, hηuu, h2c]
    push_cast
    module
  have h1 : (1 + (Q + B)ᴴ * (Q + B)).det = (1 + ((Q + B)ᴴ)ᴴ * (Q + B)ᴴ).det := by
    rw [conjTranspose_conjTranspose, det_one_add_mul_comm]
  rw [h1]
  refine (re_det_one_add_gram_add ((Q + B)ᴴ) G).1.trans ?_
  rw [hsum, det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcm : c ≤ m := by
    calc c ≤ 1 + u := div_le_self (by positivity) (by linarith)
      _ ≤ m := hm
  have h3 := re_det_one_add_smul_gram_le_pow Bᴴ hc0 hcm
  rw [conjTranspose_conjTranspose] at h3
  rw [show (1 + Bᴴ * B).det = (1 + B * Bᴴ).det from det_one_add_mul_comm _ _]
  exact h3

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem norm_embedding_eq_one_of_pow_eq_one (σ : K →+* ℂ) {x : K} {k : ℕ} (hk : 0 < k)
    (hx : x ^ k = 1) : ‖σ x‖ = 1 := by
  have h : ‖σ x‖ ^ k = 1 := by rw [← norm_pow, ← map_pow, hx, map_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').mp h

omit [NumberField K] in
theorem map_mul_conjTranspose_eq_one (σ : K →+* ℂ) {P : Matrix (Fin n) (Fin n) K}
    (hP : IsMonomial P) (hζ : ∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) :
    P.map σ * (P.map σ)ᴴ = 1 := by
  ext i i'
  obtain ⟨j₀, hj₀, hu⟩ := hP.1 i
  rw [Matrix.mul_apply, sum_eq_single j₀]
  · simp only [map_apply, conjTranspose_apply]
    by_cases hii : i = i'
    · subst hii
      obtain ⟨k, hk, hpow⟩ := hζ i j₀ hj₀
      rw [one_apply_eq, Complex.star_def, Complex.mul_conj',
        norm_embedding_eq_one_of_pow_eq_one σ hk hpow]
      simp
    · have h0 : P i' j₀ = 0 := by
        by_contra h
        obtain ⟨i₁, -, hi₁⟩ := hP.2 j₀
        exact hii ((hi₁ i hj₀).trans (hi₁ i' h).symm)
      rw [one_apply_ne hii, h0, map_zero, star_zero, mul_zero]
  · intro j _ hj
    have h0 : P i j = 0 := by
      by_contra h
      exact hj (hu j h)
    simp [h0]
  · intro h
    exact absurd (mem_univ j₀) h

theorem graphHeight_eq (A : Matrix (Fin n) (Fin n) K) :
    graphHeight A = ((∑ σ : K →+* ℂ, Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re)) / 2 +
      finiteHeight A) / Module.finrank ℚ K := rfl

theorem graphHeight_le_of_sub (A P : Matrix (Fin n) (Fin n) K) (hP : IsMonomial P)
    (hζ : ∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) {η : ℝ} (hη : 0 < η) {m : ℕ}
    (hm : 1 + 1 / η ≤ m) :
    graphHeight A ≤ n / 2 * Real.log (2 + η) + m * graphHeight (A - P) := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by have := one_div_pos.mpr hη; linarith) hm
  have hσ : ∀ σ : K →+* ℂ, Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re) ≤
      n * Real.log (2 + η) + m * Real.log ((1 + ((A - P).map σ)ᴴ * (A - P).map σ).det.re) := by
    intro σ
    have hA : A.map σ = P.map σ + (A - P).map σ := by
      rw [← Matrix.map_add _ (map_add σ)]
      congr 1
      abel
    have h := re_det_unitary_add_le (P.map σ) ((A - P).map σ)
      (map_mul_conjTranspose_eq_one σ hP hζ) hη hm
    rw [← hA] at h
    have hpos := one_le_re_det_one_add_gram ((A - P).map σ)
    have hposA := one_le_re_det_one_add_gram (A.map σ)
    calc Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re) ≤
        Real.log ((2 + η) ^ n * (1 + ((A - P).map σ)ᴴ * (A - P).map σ).det.re ^ m) :=
          Real.log_le_log (by linarith) h
      _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hsum := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (K →+* ℂ))) => hσ σ
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hsum
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = Module.finrank ℚ K := by
    exact_mod_cast NumberField.Embeddings.card K ℂ
  rw [hcard] at hsum
  have hfin : finiteHeight A ≤ finiteHeight (A - P) := by
    have h := finiteHeight_add_le (A - P) P fun i j => by
      by_cases h0 : P i j = 0
      · rw [h0]
        exact isIntegral_zero
      · obtain ⟨k, hk, hpow⟩ := hζ i j h0
        exact isIntegral_of_pow_eq_one hk hpow
    rwa [sub_add_cancel] at h
  have hf0 := finiteHeight_nonneg (A - P)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [graphHeight_eq, graphHeight_eq]
  set SA := ∑ σ : K →+* ℂ, Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re)
  set SB := ∑ σ : K →+* ℂ, Real.log ((1 + ((A - P).map σ)ᴴ * (A - P).map σ).det.re)
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hmf : 1 * finiteHeight (A - P) ≤ m * finiteHeight (A - P) :=
    mul_le_mul_of_nonneg_right hm1 hf0
  have key : SA / 2 + finiteHeight A ≤
      d * (n / 2 * Real.log (2 + η)) + m * (SB / 2 + finiteHeight (A - P)) := by linarith
  calc (SA / 2 + finiteHeight A) / d ≤
      (d * (n / 2 * Real.log (2 + η)) + m * (SB / 2 + finiteHeight (A - P))) / d :=
        (div_le_div_iff_of_pos_right hd).mpr key
    _ = n / 2 * Real.log (2 + η) + m * ((SB / 2 + finiteHeight (A - P)) / d) := by
        field_simp

theorem log_two_div_two_mul_rank_le (A : Matrix (Fin n) (Fin n) K) :
    Real.log 2 / 2 * A.rank ≤ graphHeight A := by
  have h1 := log_minorCount_div_two_le_graphHeight A
  have h3 : Real.log ((2 : ℝ) ^ A.rank) ≤ Real.log (minorCount A) :=
    Real.log_le_log (by positivity) (by exact_mod_cast two_pow_rank_le_minorCount A)
  rw [Real.log_pow] at h3
  linarith

theorem theta_nonneg (A : Matrix (Fin n) (Fin n) K) :
    0 ≤ ((n : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) := by
  have h1 : (A.rank : ℝ) ≤ n := by
    have := Matrix.rank_le_width A
    exact_mod_cast this
  have h2 := log_two_div_two_mul_rank_le A
  linarith

theorem exists_delta_converse (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (A P : Matrix (Fin n) (Fin n) K), IsMonomial P →
      (∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) →
        graphHeight (A - P) ≤ δ * n →
          ((n : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) ≤ ε * n := by
  set m : ℕ := ⌈1 + 1 / ε⌉₊ with hmdef
  have hm : 1 + 1 / ε ≤ m := Nat.le_ceil _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := 2 / Real.log 2 + 1 + m with hC
  have hCpos : 0 < C := by rw [hC]; positivity
  refine ⟨ε / (2 * C), by positivity, fun n A P hP hζ hB => ?_⟩
  have hh := graphHeight_le_of_sub A P hP hζ hε hm
  have hk := log_two_div_two_mul_rank_le (A - P)
  have hr : (n : ℝ) ≤ A.rank + (A - P).rank := by
    exact_mod_cast le_rank_add_of_rank_sub_le A P hP le_rfl
  have hl : Real.log (2 + ε) - Real.log 2 ≤ ε / 2 := by
    rw [← Real.log_div (by linarith) two_ne_zero]
    have := Real.log_le_sub_one_of_pos (show 0 < (2 + ε) / 2 by positivity)
    linarith [show (2 + ε) / 2 - 1 = ε / 2 by ring]
  have hB0 : 0 ≤ graphHeight (A - P) := le_trans (by positivity) hk
  have hkr : ((A - P).rank : ℝ) ≤ 2 / Real.log 2 * graphHeight (A - P) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmain : ((n : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) ≤
      C * graphHeight (A - P) + n * (ε / 4) := by
    have e1 : (n : ℝ) / 2 * Real.log (2 + ε) =
        n / 2 * Real.log 2 + n / 2 * (Real.log (2 + ε) - Real.log 2) := by ring
    have e2 : (n : ℝ) / 2 * (Real.log (2 + ε) - Real.log 2) ≤ n / 2 * (ε / 2) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have h5 : Real.log 2 / 2 * ((n : ℝ) - A.rank) ≤ Real.log 2 / 2 * (A - P).rank :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hC]
    linarith
  have hCB : C * graphHeight (A - P) ≤ C * (ε / (2 * C) * n) :=
    mul_le_mul_of_nonneg_left hB hCpos.le
  have e3 : C * (ε / (2 * C) * n) = ε / 2 * n := by field_simp
  have h6 : 0 ≤ ε * n := by positivity
  linarith

end B0092
