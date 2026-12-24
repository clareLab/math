module

public import B0092.Rigidity.CommonPoint
public import B0092.Rigidity.Rows
public import B0092.Rigidity.RootsOfUnity
public import B0092.Rigidity.Converse
public import B0092.Statements.Main

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements B0092.Statements NumberField

universe u

theorem re_mul_conjTranspose_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ((X * Xᴴ) i i).re = ∑ j, ‖X i j‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem re_conjTranspose_mul_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    ((Xᴴ * X) j j).re = ∑ i, ‖X i j‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem sum_norm_sq_polarFactor_row_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ∑ j, ‖polarFactor M i j‖ ^ 2 ≤ 1 := by
  obtain ⟨hH, hI⟩ := isHermitian_idempotent_polar M
  rw [← re_mul_conjTranspose_apply]
  exact (re_diag_le_one_of_idempotent hH hI i).2

theorem sum_norm_sq_polarFactor_col_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    ∑ i, ‖polarFactor M i j‖ ^ 2 ≤ 1 := by
  have hH : ((polarFactor M)ᴴ * polarFactor M)ᴴ = (polarFactor M)ᴴ * polarFactor M := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hI : (polarFactor M)ᴴ * polarFactor M * ((polarFactor M)ᴴ * polarFactor M) =
      (polarFactor M)ᴴ * polarFactor M := by
    have h := polarFactor_mul_support M
    rw [← polarFactor_conjTranspose_mul M] at h
    rw [Matrix.mul_assoc, h]
  rw [← re_conjTranspose_mul_apply]
  exact (re_diag_le_one_of_idempotent hH hI j).2

theorem frobeniusNormSq_polarFactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusNormSq (polarFactor M) = M.rank := by
  classical
  rw [← re_trace_conjTranspose_mul, polarFactor_conjTranspose_mul,
    trace_unitary_conj (gramUnitary_star_mul M), trace_diagonal, Complex.re_sum,
    ← card_gramSupport M]
  simp only [Complex.ofReal_re]
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  by_cases h : gramEigenvalues M k = 0 <;> simp [h]

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem meanSqNorm_polarEntry (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    meanSqNorm (polarEntry A i j) =
      (∑ σ : K →+* ℂ, ‖polarFactor (A.map σ) i j‖ ^ 2) / Module.finrank ℚ K := rfl

theorem sum_meanSqNorm_polarEntry_row_le (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    ∑ j, meanSqNorm (polarEntry A i j) ≤ 1 := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real
  simp only [meanSqNorm_polarEntry, ← sum_div]
  rw [div_le_one hd, sum_comm]
  calc ∑ σ : K →+* ℂ, ∑ j, ‖polarFactor (A.map σ) i j‖ ^ 2 ≤ ∑ _σ : K →+* ℂ, (1 : ℝ) :=
        sum_le_sum fun σ _ => sum_norm_sq_polarFactor_row_le _ i
    _ = Module.finrank ℚ K := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one, card_embeddings_real]

theorem sum_meanSqNorm_polarEntry_col_le (A : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    ∑ i, meanSqNorm (polarEntry A i j) ≤ 1 := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real
  simp only [meanSqNorm_polarEntry, ← sum_div]
  rw [div_le_one hd, sum_comm]
  calc ∑ σ : K →+* ℂ, ∑ i, ‖polarFactor (A.map σ) i j‖ ^ 2 ≤ ∑ _σ : K →+* ℂ, (1 : ℝ) :=
        sum_le_sum fun σ _ => sum_norm_sq_polarFactor_col_le _ j
    _ = Module.finrank ℚ K := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one, card_embeddings_real]

theorem sum_sum_meanSqNorm_polarEntry (A : Matrix (Fin n) (Fin n) K) :
    ∑ i, ∑ j, meanSqNorm (polarEntry A i j) = A.rank := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real
  simp only [meanSqNorm_polarEntry, ← sum_div]
  rw [div_eq_iff hd.ne']
  calc ∑ i, ∑ j, ∑ σ : K →+* ℂ, ‖polarFactor (A.map σ) i j‖ ^ 2 =
        ∑ i, ∑ σ : K →+* ℂ, ∑ j, ‖polarFactor (A.map σ) i j‖ ^ 2 :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ σ : K →+* ℂ, ∑ i, ∑ j, ‖polarFactor (A.map σ) i j‖ ^ 2 := sum_comm
    _ = ∑ _σ : K →+* ℂ, (A.rank : ℝ) := sum_congr rfl fun σ _ => by
        rw [← rank_map_embedding σ A, ← frobeniusNormSq_polarFactor]
        rfl
    _ = A.rank * Module.finrank ℚ K := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_embeddings_real, mul_comm]

theorem rank_le_of_graphHeight_le {A : Matrix (Fin n) (Fin n) K} {ε : ℝ}
    (h : graphHeight A ≤ ε * n) : (A.rank : ℝ) ≤ 2 * ε * n / Real.log 2 := by
  have h1 := log_two_div_two_mul_rank_le A
  have hl := Real.log_pos one_lt_two
  rw [le_div_iff₀ hl]
  linarith

theorem exists_delta_monomial (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      ((n : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) ≤ δ * n →
        ∃ P : Matrix (Fin n) (Fin n) K, IsMonomial P ∧
          (∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) ∧
          graphHeight (A - P) ≤ ε * n ∧ ((A - P).rank : ℝ) ≤ 2 * ε * n / Real.log 2 := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_latticeCoord_bound (K := K)
  obtain ⟨γ, hγ0, hγ1, hgap⟩ := exists_gap (K := K)
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, C3 = ∑ l, meanSqNorm (canonicalEmbedding.latticeBasis K l) :=
    ⟨_, rfl⟩
  have hC30 : 0 ≤ C3 := by rw [hC3]; exact sum_nonneg fun l _ => meanSqNorm_nonneg _
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact Nat.cast_nonneg _
  have hd0 : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C3 * D * (4 * Real.pi ^ 2 * C ^ 2) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hπC : 0 < 4 * Real.pi ^ 2 * C ^ 2 := by positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / (4 * Real.pi ^ 2 * C ^ 2))
      (min ((γ / 4) ^ 2 / (B + 1)) (ε / (4 * (B + 1)))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηa : η ≤ 1 / (4 * Real.pi ^ 2 * C ^ 2) := by rw [hη]; exact min_le_left _ _
  have hηb : η ≤ (γ / 4) ^ 2 / (B + 1) := by
    rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hηc : η ≤ ε / (4 * (B + 1)) := by
    rw [hη]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h1 : 2 * Real.pi ^ 2 * (C ^ 2 * η) ≤ 1 / 2 := by
    have := (le_div_iff₀ hπC).mp hηa
    linarith
  have h2 : B * η ≤ (γ / 4) ^ 2 := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < B + 1)).mp hηb
    linarith [hη0]
  have h3 : B * η ≤ ε / 4 := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (B + 1))).mp hηc
    linarith [hη0]
  obtain ⟨δc, hδcdef⟩ : ∃ δc : ℝ, δc = min 1 (ε * η / 544) := ⟨_, rfl⟩
  have hδc0 : 0 < δc := by rw [hδcdef]; exact lt_min one_pos (by positivity)
  have hδc1 : δc ≤ 1 := by rw [hδcdef]; exact min_le_left _ _
  have hδc2 : δc ≤ ε * η / 544 := by rw [hδcdef]; exact min_le_right _ _
  have hδcsq : δc ^ 2 ≤ ε * η / 544 := by nlinarith [mul_le_mul_of_nonneg_left hδc1 hδc0.le]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 8 * Real.log (8 / δc ^ 2) / δc ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    have : 1 ≤ 8 / δc ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have := Real.log_nonneg this
    positivity
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min (ε / 72)
      ((ε * η / 32) ^ 2 / ((1 + 4 * c) * Module.finrank ℚ K)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact lt_min (by positivity) (by positivity)
  have hθa : θ ≤ ε / 72 := by rw [hθ]; exact min_le_left _ _
  have hθb : (1 + 4 * c) * Module.finrank ℚ K * θ ≤ (ε * η / 32) ^ 2 := by
    have h := min_le_right (ε / 72) ((ε * η / 32) ^ 2 / ((1 + 4 * c) * Module.finrank ℚ K))
    rw [← hθ, le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨θ, hθ0, fun n A hΘ => ?_⟩
  have hr : (A.rank : ℝ) ≤ n := by exact_mod_cast Matrix.rank_le_width A
  have hΔ0 := defect_nonneg A
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnr : (n : ℝ) - A.rank ≤ θ * n := by linarith
  have hΔ : graphHeight A - Real.log 2 / 2 * A.rank ≤ θ * n := by linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hh := graphHeight_sub_le A 0 fun i => i.elim0
    simp only [univ_eq_empty, sum_empty, add_zero] at hh
    have hh' : graphHeight (A - 0) ≤ ε * ((0 : ℕ) : ℝ) := by
      simp only [Nat.cast_zero, mul_zero] at hΔ ⊢
      linarith
    exact ⟨0, ⟨fun i => i.elim0, fun j => j.elim0⟩, fun i => i.elim0, hh',
      rank_le_of_graphHeight_le hh'⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨y, lam, hcp⟩ := exists_common_point A hn hδc0 hδc1
  rw [← hc] at hcp
  have hfh := finiteHeight_le_defect A
  have hres := residual_bound A
  have hMt : finiteHeight A + c * ∑ σ : K →+* ℂ, Real.log ((1 + (A.map σ -
      polarFactor (A.map σ))ᴴ * (A.map σ - polarFactor (A.map σ))).det.re) ≤
      (2 + 8 * c) * Module.finrank ℚ K * (θ * n) := by
    have h4 := mul_le_mul_of_nonneg_left hres hc0
    have h5 : (2 + 8 * c) * Module.finrank ℚ K *
        (graphHeight A - Real.log 2 / 2 * A.rank) ≤
        (2 + 8 * c) * Module.finrank ℚ K * (θ * n) :=
      mul_le_mul_of_nonneg_left hΔ (by positivity)
    linarith
  have hsqrt : Real.sqrt (n * (finiteHeight A + c * ∑ σ : K →+* ℂ, Real.log ((1 +
      (A.map σ - polarFactor (A.map σ))ᴴ * (A.map σ - polarFactor (A.map σ))).det.re)) / 2) ≤
      n * (ε * η / 32) := by
    have h6 : n * (finiteHeight A + c * ∑ σ : K →+* ℂ, Real.log ((1 +
        (A.map σ - polarFactor (A.map σ))ᴴ * (A.map σ - polarFactor (A.map σ))).det.re)) / 2 ≤
        (n * (ε * η / 32)) ^ 2 := by
      have h7 := mul_le_mul_of_nonneg_left hMt hn0
      have h8 : (n : ℝ) * ((2 + 8 * c) * Module.finrank ℚ K * (θ * n)) / 2 =
          n ^ 2 * ((1 + 4 * c) * Module.finrank ℚ K * θ) := by ring
      have h9 := mul_le_mul_of_nonneg_left hθb (sq_nonneg (n : ℝ))
      linarith
    calc Real.sqrt _ ≤ Real.sqrt ((n * (ε * η / 32)) ^ 2) := Real.sqrt_le_sqrt h6
      _ = n * (ε * η / 32) := Real.sqrt_sq (by positivity)
  obtain ⟨avg, havg⟩ : ∃ avg : Fin n → ℝ, avg = fun i =>
      (∑ x : Fin n → Bool, meanSqNorm ((∑ j, if x j then polarEntry A i j else 0) - y i -
        canonicalEmbedding K (lam i x : K))) / 2 ^ n := ⟨_, rfl⟩
  have havg0 : ∀ i, 0 ≤ avg i := fun i => by
    rw [havg]
    exact div_nonneg (sum_nonneg fun x _ => meanSqNorm_nonneg _) (by positivity)
  have hE : ∑ i, avg i ≤ n * ε * η / 8 := by
    have h10 : ∑ i, avg i ≤ 2 * (n * (ε * η / 32)) + 34 * δc ^ 2 * n := by
      simp only [havg]
      linarith
    have h18 := mul_le_mul_of_nonneg_right hδcsq hn0
    linarith
  obtain ⟨rs, hrs⟩ : ∃ rs : Fin n → ℝ, rs = fun i => ∑ j, meanSqNorm (polarEntry A i j) :=
    ⟨_, rfl⟩
  have hrs1 : ∀ i, rs i ≤ 1 := fun i => by rw [hrs]; exact sum_meanSqNorm_polarEntry_row_le A i
  have hrsum : ∑ i, rs i = A.rank := by rw [hrs]; exact sum_sum_meanSqNorm_polarEntry A
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n), G = univ.filter fun i => avg i ≤ η ∧ 1 / 2 ≤ rs i :=
    ⟨_, rfl⟩
  have hmemG : ∀ i ∈ G, avg i ≤ η ∧ 1 / 2 ≤ rs i := fun i hi => by
    rw [hG] at hi; exact (mem_filter.mp hi).2
  have hgood : ∀ i, avg i ≤ η → ∑ j, meanSqNorm (polarEntry A i j -
      canonicalEmbedding K ((roundToInteger (polarEntry A i j) : 𝓞 K) : K)) ≤ B * η := by
    intro i hi
    have hi' : (∑ x : Fin n → Bool, meanSqNorm ((∑ j, if x j then polarEntry A i j else 0) -
        y i - canonicalEmbedding K (lam i x : K))) / 2 ^ n ≤ η := by
      rw [havg] at hi; exact hi
    have hl := fun l => sum_coord_sq_le hC (polarEntry A i) (y i) (lam i) h1 hi' l
    have hψ : ∀ t : ℝ, distToNearestInt t ^ 2 = (t - round t) ^ 2 := fun t => by
      unfold distToNearestInt
      exact sq_abs _
    calc ∑ j, meanSqNorm (polarEntry A i j -
          canonicalEmbedding K ((roundToInteger (polarEntry A i j) : 𝓞 K) : K)) ≤
          ∑ j, C3 * ∑ l, (((latticeCoord l (polarEntry A i j)).re -
            round (latticeCoord l (polarEntry A i j)).re) ^ 2 +
              (latticeCoord l (polarEntry A i j)).im ^ 2) :=
          sum_le_sum fun j _ => by rw [hC3]; exact meanSqNorm_sub_roundToInteger_le _
      _ = C3 * ∑ l, ∑ j, (distToNearestInt (latticeCoord l (polarEntry A i j)).re ^ 2 +
            (latticeCoord l (polarEntry A i j)).im ^ 2) := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
          rw [hψ]
      _ ≤ C3 * ∑ _l : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
            4 * Real.pi ^ 2 * (C ^ 2 * η) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => hl l) hC30
      _ = B * η := by
          rw [sum_const, card_univ, nsmul_eq_mul, hB, hD]
          ring
  obtain ⟨P, hPm, hPζ, hPsum⟩ := exists_monomial_of_rows hγ0 hγ1 hgap (polarEntry A)
    (fun i j => roundToInteger (polarEntry A i j)) G
    (sum_meanSqNorm_polarEntry_row_le A) (sum_meanSqNorm_polarEntry_col_le A)
    (fun i hi => by have := (hmemG i hi).2; rw [hrs] at this; exact this)
    (fun i hi => (hgood i (hmemG i hi).1).trans h2)
  have hPint : ∀ i j, IsIntegral ℤ (P i j) := by
    intro i j
    by_cases h : P i j = 0
    · rw [h]; exact isIntegral_zero
    · obtain ⟨k, hk, hpow⟩ := hPζ i j h
      exact isIntegral_of_pow_eq_one hk hpow
  have hGsum : ∑ i ∈ G, ∑ j, meanSqNorm (polarEntry A i j -
      canonicalEmbedding K ((roundToInteger (polarEntry A i j) : 𝓞 K) : K)) ≤ n * (B * η) := by
    calc _ ≤ ∑ _i ∈ G, B * η := sum_le_sum fun i hi => hgood i (hmemG i hi).1
      _ = G.card * (B * η) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ n * (B * η) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := card_le_univ G
          rw [Fintype.card_fin] at this
          exact_mod_cast this
  have hbad1 : ((univ.filter fun i => η < avg i).card : ℝ) * η ≤ n * ε * η / 8 := by
    have h11 := card_nsmul_le_sum (univ.filter fun i => η < avg i) avg η
      fun i hi => (mem_filter.mp hi).2.le
    rw [nsmul_eq_mul] at h11
    have h12 : ∑ i ∈ univ.filter (fun i => η < avg i), avg i ≤ ∑ i, avg i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => havg0 i
    linarith
  have hbad1' : ((univ.filter fun i => η < avg i).card : ℝ) ≤ n * ε / 8 := by
    have h13 : n * ε * η / 8 = n * ε / 8 * η := by ring
    rw [h13] at hbad1
    exact le_of_mul_le_mul_right hbad1 hη0
  have hbad2 : ((univ.filter fun i => rs i < 1 / 2).card : ℝ) ≤ 2 * (θ * n) := by
    have h11 := card_nsmul_le_sum (univ.filter fun i => rs i < 1 / 2) (fun i => 1 - rs i)
      (1 / 2) fun i hi => by have := (mem_filter.mp hi).2; show 1 / 2 ≤ 1 - rs i; linarith
    rw [nsmul_eq_mul] at h11
    have h12 : ∑ i ∈ univ.filter (fun i => rs i < 1 / 2), (1 - rs i) ≤ ∑ i, (1 - rs i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by linarith [hrs1 i]
    have h13 : ∑ i, (1 - rs i) = n - A.rank := by
      rw [sum_sub_distrib, hrsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hGc : (Gᶜ.card : ℝ) ≤ n * ε / 8 + 2 * (θ * n) := by
    have hsub : Gᶜ ⊆ (univ.filter fun i => η < avg i) ∪ univ.filter fun i => rs i < 1 / 2 := by
      intro i hi
      rw [mem_compl, hG, mem_filter] at hi
      rw [mem_union, mem_filter, mem_filter]
      rcases not_and_or.mp (fun h => hi ⟨mem_univ _, h⟩) with h | h
      · exact Or.inl ⟨mem_univ _, not_le.mp h⟩
      · exact Or.inr ⟨mem_univ _, not_le.mp h⟩
    have h14 := (card_le_card hsub).trans (card_union_le _ _)
    have h15 : (Gᶜ.card : ℝ) ≤ ((univ.filter fun i => η < avg i).card : ℝ) +
        ((univ.filter fun i => rs i < 1 / 2).card : ℝ) := by exact_mod_cast h14
    linarith
  have hheight := graphHeight_sub_le A P hPint
  have hfinal : graphHeight (A - P) ≤ ε * n := by
    have h16 : (n : ℝ) * (B * η) ≤ n * (ε / 4) := mul_le_mul_of_nonneg_left h3 hn0
    have h17 : 18 * (θ * n) ≤ ε / 4 * n := by
      linarith [mul_le_mul_of_nonneg_right hθa hn0]
    linarith
  exact ⟨P, hPm, hPζ, hfinal, rank_le_of_graphHeight_le hfinal⟩

theorem near_minimal_height : NearMinimalHeight.{u} := by
  intro K _ _ ε hε
  obtain ⟨δ1, hδ1, h1⟩ := exists_delta_monomial (K := K) ε hε
  obtain ⟨δ2, hδ2, h2⟩ := exists_delta_converse (K := K) ε hε
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun n A => ⟨theta_nonneg A, fun hΘ => h1 n A
    (hΘ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))),
    fun P hP hζ hh => h2 n A P hP hζ
      (hh.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))⟩⟩

end B0092
