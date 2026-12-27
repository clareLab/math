module

public import B0156.Sampling.BandSampling

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def samplingTerm (X D τ : ℝ) (N : ℕ) : ℝ :=
  N * ((τ / (8 * max 1 X)) ^ 2 * (2 * max 1 X * D)) *
      (1 + (τ / (8 * max 1 X)) ^ 2 * (4 * max 1 X)) ^ N /
    (Real.exp (τ / (8 * max 1 X) * (N * τ)) - τ / (8 * max 1 X) * (N * τ) - 1)

lemma exp_sub_sub_one_pos {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - x - 1 := by
  have := Real.add_one_lt_exp hx.ne'
  linarith

lemma samplingTerm_le {X D τ : ℝ} {N : ℕ} (hD : 0 ≤ D) (hN : 32 * max 1 X ≤ N * τ ^ 2) :
    samplingTerm X D τ N ≤ D * Real.exp (-(N * τ ^ 2 / (32 * max 1 X))) := by
  unfold samplingTerm
  set K := max 1 X with hKdef
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  set u : ℝ := N * τ ^ 2 / K with hu
  have hu32 : 32 ≤ u := by
    rw [hu, le_div_iff₀ hK0]
    linarith
  have hθt : τ / (8 * K) * (N * τ) = u / 8 := by
    rw [hu]
    ring
  have hpow : (1 + (τ / (8 * K)) ^ 2 * (4 * K)) ^ N ≤ Real.exp (u / 16) := by
    have h1 := Real.add_one_le_exp ((τ / (8 * K)) ^ 2 * (4 * K))
    have h2 : 0 ≤ 1 + (τ / (8 * K)) ^ 2 * (4 * K) := by positivity
    calc _ ≤ Real.exp ((τ / (8 * K)) ^ 2 * (4 * K)) ^ N :=
          pow_le_pow_left₀ h2 (by linarith) N
      _ = Real.exp (N * ((τ / (8 * K)) ^ 2 * (4 * K))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (u / 16) := by
          congr 1
          rw [hu]
          field_simp
          ring
  have hfirst : (N : ℝ) * ((τ / (8 * K)) ^ 2 * (2 * K * D)) = u * D / 32 := by
    rw [hu]
    field_simp
    ring
  have hu0 : 0 ≤ u := by linarith
  have hden : Real.exp (u / 8) / 2 ≤ Real.exp (u / 8) - u / 8 - 1 := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 8) (by positivity)
    nlinarith [hu32, this]
  have hq : u / 16 ≤ Real.exp (u / 32) := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 32) (by positivity)
    nlinarith [sq_nonneg (u / 32 - 1)]
  have hr : (N : ℝ) * τ ^ 2 / (32 * K) = u / 32 := by
    rw [hu]
    ring
  have he : Real.exp (-(u / 32)) * Real.exp (u / 8) = Real.exp (u / 16) * Real.exp (u / 32) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hθt, hfirst, hr]
  calc u * D / 32 * (1 + (τ / (8 * K)) ^ 2 * (4 * K)) ^ N / (Real.exp (u / 8) - u / 8 - 1) ≤
        u * D / 32 * Real.exp (u / 16) / (Real.exp (u / 8) / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by positivity))
          (by positivity) hden
    _ = D * Real.exp (u / 16) * (u / 16) / Real.exp (u / 8) := by
        field_simp
        ring
    _ ≤ D * Real.exp (u / 16) * Real.exp (u / 32) / Real.exp (u / 8) := by gcongr
    _ = D * Real.exp (-(u / 32)) := by
        rw [div_eq_iff (Real.exp_pos _).ne', mul_assoc D (Real.exp (-(u / 32))), he]
        ring

variable {lam : ι → ℝ}

lemma scaleVector_inverseRoot_sqrt (x : ι → ℂ) :
    scaleVector (inverseRoot lam) (scaleVector (fun i => Real.sqrt (lam i)) x) =
      restrictVector (positiveSet lam) x := by
  ext i
  by_cases h : 0 < lam i
  · have hmem : i ∈ positiveSet lam := mem_filter.mpr ⟨mem_univ _, h⟩
    simp only [scaleVector, inverseRoot, h, ite_true, restrictVector, hmem]
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne',
      Complex.ofReal_one, one_mul]
  · have hmem : i ∉ positiveSet lam := fun hh => h (mem_filter.mp hh).2
    simp [scaleVector, inverseRoot, h, restrictVector, hmem]

lemma sqNorm_scaleVector_sqrt (hl : ∀ i, 0 ≤ lam i) (x : ι → ℂ) :
    sqNorm (scaleVector (fun i => Real.sqrt (lam i)) x) =
      hermitianForm (diagonal fun i => (lam i : ℂ)) x := by
  rw [hermitianForm_diagonal]
  unfold sqNorm scaleVector
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hl i)]

lemma restrictVector_scaleVector_sqrt (hl : ∀ i, 0 ≤ lam i) (x : ι → ℂ) :
    restrictVector (positiveSet lam) (scaleVector (fun i => Real.sqrt (lam i)) x) =
      scaleVector (fun i => Real.sqrt (lam i)) x := by
  ext i
  by_cases h : 0 < lam i
  · have hmem : i ∈ positiveSet lam := mem_filter.mpr ⟨mem_univ _, h⟩
    simp [restrictVector, hmem]
  · have hmem : i ∉ positiveSet lam := fun hh => h (mem_filter.mp hh).2
    have h0 : lam i = 0 := le_antisymm (not_lt.mp h) (hl i)
    simp [restrictVector, hmem, scaleVector, h0]

lemma scaleVector_inverseRoot_restrictVector (x : ι → ℂ) :
    scaleVector (inverseRoot lam) (restrictVector (positiveSet lam) x) =
      scaleVector (inverseRoot lam) x := by
  ext i
  by_cases h : 0 < lam i
  · have hmem : i ∈ positiveSet lam := mem_filter.mpr ⟨mem_univ _, h⟩
    simp [scaleVector, restrictVector, hmem]
  · have hmem : i ∉ positiveSet lam := fun hh => h (mem_filter.mp hh).2
    simp [scaleVector, inverseRoot, restrictVector, hmem, h]

omit [DecidableEq ι] in
lemma isHermitian_mul_self_of_isHermitian {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (B * B).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, hB.eq]

theorem exists_sample_spectral {β κ : Type*} [Fintype β] {E : Finset κ} (hE : E.Nonempty)
    (lam : β → ι → ℝ) (g : β → ℝ) (A : β → κ → Matrix ι ι ℂ) {b τ : ℝ} {Lb N : ℕ}
    (hl : ∀ ν i, 0 ≤ lam ν i) (hg : ∀ ν, 0 < g ν) (hgap : ∀ ν i, lam ν i = 0 ∨ g ν ≤ lam ν i)
    (hLb : ∀ ν i, lam ν i < 2 ^ Lb * g ν) (hA : ∀ ν, ∀ e ∈ E, (A ν e).PosSemidef) (hb0 : 0 ≤ b)
    (hb : ∀ ν, ∀ e ∈ E, A ν e ≤ (b : ℂ) • 1)
    (hsum : ∀ ν, ∑ e ∈ E, A ν e = diagonal fun i => (lam ν i : ℂ)) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hN0 : 0 < N)
    (hN : ∑ ν, ∑ l ∈ range Lb, 2 * samplingTerm (E.card * b / (2 ^ l * g ν))
      (bandSet (lam ν) (g ν) l).card τ N < 1) :
    ∃ s : Fin N → κ, (∀ k, s k ∈ E) ∧ ∀ ν x,
      |(E.card / N : ℝ) * ∑ k, hermitianForm (A ν (s k)) x -
          hermitianForm (diagonal fun i => (lam ν i : ℂ)) x| ≤
        τ * (1 + 2 * Real.sqrt (Lb + 1)) * hermitianForm (diagonal fun i => (lam ν i : ℂ)) x := by
  classical
  have hm0 : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hm0' : (E.card : ℝ) ≠ 0 := hm0.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNr' : (N : ℝ) ≠ 0 := hNr.ne'
  set B : β → ℕ → κ → Matrix ι ι ℂ := fun ν l e => bandMatrix (lam ν) (g ν) l E.card (A ν e)
    with hBdef
  set Kl : β → ℕ → ℝ := fun ν l => max 1 (E.card * b / (2 ^ l * g ν)) with hKl
  have hKl1 : ∀ ν l, 1 ≤ Kl ν l := fun ν l => le_max_left _ _
  have hBh : ∀ ν l, ∀ e ∈ E, (B ν l e).IsHermitian := fun ν l e he =>
    isHermitian_bandMatrix (hA ν e he).isHermitian l _
  have hBabs : ∀ ν l, ∀ e ∈ E, ∀ x, |hermitianForm (B ν l e) x| ≤ Kl ν l * sqNorm x :=
    fun ν l e he x => abs_hermitianForm_bandMatrix_le (hg ν) l hm0.le (hA ν e he) hb0 (hb ν e he) x
  have hp1 : ∑ _e ∈ E, (1 / E.card : ℝ) = 1 := by
    rw [sum_const, nsmul_eq_mul]
    field_simp
  set V : β → ℕ → Matrix ι ι ℂ := fun ν l =>
    ∑ e ∈ E, ((1 / E.card : ℝ) : ℂ) • (B ν l e * B ν l e) with hV
  have hVh : ∀ ν l, (V ν l).IsHermitian := fun ν l =>
    isHermitian_finset_sum _ _ fun e he =>
      isHermitian_ofReal_smul_matrix (isHermitian_mul_self_of_isHermitian (hBh ν l e he)) _
  have hformV : ∀ ν l x,
      hermitianForm (V ν l) x = (1 / E.card) * ∑ e ∈ E, sqNorm (B ν l e *ᵥ x) := by
    intro ν l x
    change hermitianForm (∑ e ∈ E, ((1 / E.card : ℝ) : ℂ) • (B ν l e * B ν l e)) x = _
    rw [hermitianForm_sum, mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [hermitianForm_smul, hermitianForm_mul_self (hBh ν l e he)]
  have hVpsd : ∀ ν l, (V ν l).PosSemidef := fun ν l =>
    posSemidef_of_hermitianForm_nonneg (hVh ν l) fun x => by
      rw [hformV]
      exact mul_nonneg (by positivity) (sum_nonneg fun e _ => sqNorm_nonneg _)
  have hVv : ∀ ν l, V ν l ≤ ((4 * Kl ν l : ℝ) : ℂ) • 1 := fun ν l =>
    le_of_hermitianForm_le (hVh ν l) (isHermitian_ofReal_smul_matrix isHermitian_one _)
      fun x => by
        rw [hformV, hermitianForm_smul, hermitianForm_one]
        have h : ∑ e ∈ E, sqNorm (B ν l e *ᵥ x) ≤ E.card * (4 * Kl ν l * sqNorm x) :=
          sum_sqNorm_bandMatrix_le (hg ν) l (hA ν) hb0 (hb ν) (hl ν) (hsum ν) x
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0]
        linarith
  have htr : ∀ ν l, (V ν l).trace.re ≤ 2 * Kl ν l * (bandSet (lam ν) (g ν) l).card := by
    intro ν l
    change (∑ e ∈ E, ((1 / E.card : ℝ) : ℂ) • (B ν l e * B ν l e)).trace.re ≤ _
    rw [trace_sum, Complex.re_sum]
    have h1 : ∀ e ∈ E, (((1 / E.card : ℝ) : ℂ) • (B ν l e * B ν l e)).trace.re =
        1 / E.card * frobeniusSq (B ν l e) := fun e he => by
      rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul, frobeniusSq_eq_re_trace,
        (hBh ν l e he).eq]
    rw [sum_congr rfl h1, ← mul_sum]
    have h2 : ∑ e ∈ E, frobeniusSq (B ν l e) ≤
        E.card * (2 * Kl ν l * (bandSet (lam ν) (g ν) l).card) :=
      sum_frobeniusSq_bandMatrix_le (hg ν) l (hA ν) hb0 (hb ν) (hl ν) (hsum ν)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0]
    linarith
  set J : Finset (β × ℕ × Bool) := univ ×ˢ (range Lb ×ˢ univ) with hJ
  set Y : β × ℕ × Bool → κ → Matrix ι ι ℂ := fun j e =>
    cond j.2.2 (B j.1 j.2.1 e) (-B j.1 j.2.1 e) with hY
  have hYh : ∀ j ∈ J, ∀ e ∈ E, (Y j e).IsHermitian := by
    rintro ⟨ν, l, σ⟩ _ e he
    cases σ
    · exact (hBh ν l e he).neg
    · exact hBh ν l e he
  have hYL : ∀ j ∈ J, ∀ e ∈ E, Y j e ≤ ((Kl j.1 j.2.1 : ℝ) : ℂ) • 1 := by
    rintro ⟨ν, l, σ⟩ hj e he
    refine le_of_hermitianForm_le (hYh _ hj e he)
      (isHermitian_ofReal_smul_matrix isHermitian_one _) fun x => ?_
    rw [hermitianForm_smul, hermitianForm_one]
    dsimp only
    have h := abs_le.mp (hBabs ν l e he x)
    cases σ
    · change hermitianForm (-B ν l e) x ≤ _
      rw [hermitianForm_neg]
      linarith
    · change hermitianForm (B ν l e) x ≤ _
      linarith
  have hmean : ∀ j ∈ J, ∑ e ∈ E, ((1 / E.card : ℝ) : ℂ) • Y j e = 0 := by
    rintro ⟨ν, l, σ⟩ _
    have h : ∑ e ∈ E, ((1 / E.card : ℝ) : ℂ) • B ν l e = 0 :=
      sum_bandMatrix_eq_zero (lam := lam ν) (g := g ν) rfl (hsum ν) l
    cases σ
    · change ∑ e ∈ E, ((1 / E.card : ℝ) : ℂ) • -B ν l e = 0
      simp only [smul_neg, sum_neg_distrib, h, neg_zero]
    · exact h
  have hvar : ∀ j ∈ J, ∑ e ∈ E, ((1 / E.card : ℝ) : ℂ) • (Y j e * Y j e) ≤ V j.1 j.2.1 := by
    rintro ⟨ν, l, σ⟩ _
    cases σ
    · change ∑ e ∈ E, ((1 / E.card : ℝ) : ℂ) • (-B ν l e * -B ν l e) ≤ V ν l
      simp only [neg_mul_neg]
      exact le_rfl
    · exact le_rfl
  have hden : ∀ ν l, 0 < Real.exp (τ / (8 * Kl ν l) * (N * τ)) -
      τ / (8 * Kl ν l) * (N * τ) - 1 := fun ν l => by
    have : 0 < Kl ν l := by linarith [hKl1 ν l]
    exact exp_sub_sub_one_pos (by positivity)
  have hterm : ∀ ν l, N * ((τ / (8 * Kl ν l)) ^ 2 * (V ν l).trace.re) *
      (1 + (τ / (8 * Kl ν l)) ^ 2 * (4 * Kl ν l)) ^ N /
        (Real.exp (τ / (8 * Kl ν l) * (N * τ)) - τ / (8 * Kl ν l) * (N * τ) - 1) ≤
      samplingTerm (E.card * b / (2 ^ l * g ν)) (bandSet (lam ν) (g ν) l).card τ N := by
    intro ν l
    have hK0 : 0 ≤ Kl ν l := by linarith [hKl1 ν l]
    show _ ≤ N * ((τ / (8 * Kl ν l)) ^ 2 * (2 * Kl ν l * (bandSet (lam ν) (g ν) l).card)) *
      (1 + (τ / (8 * Kl ν l)) ^ 2 * (4 * Kl ν l)) ^ N /
        (Real.exp (τ / (8 * Kl ν l) * (N * τ)) - τ / (8 * Kl ν l) * (N * τ) - 1)
    refine div_le_div_of_nonneg_right ?_ (hden ν l).le
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ hNr.le
    exact mul_le_mul_of_nonneg_left (htr ν l) (sq_nonneg _)
  have hN' : ∑ j ∈ J, N * ((τ / (8 * Kl j.1 j.2.1)) ^ 2 * (V j.1 j.2.1).trace.re) *
      (1 + (τ / (8 * Kl j.1 j.2.1)) ^ 2 * (4 * Kl j.1 j.2.1)) ^ N /
        (Real.exp (τ / (8 * Kl j.1 j.2.1) * (N * τ)) -
          τ / (8 * Kl j.1 j.2.1) * (N * τ) - 1) < 1 := by
    refine lt_of_le_of_lt ?_ hN
    rw [hJ]
    simp only [sum_product, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_ofNat]
    exact sum_le_sum fun ν _ => sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (hterm ν l) zero_le_two
  obtain ⟨s, hs, hle⟩ := exists_sample_forall_le_smul_one (G := E)
    (p := fun _ => 1 / (E.card : ℝ)) (fun _ _ => div_nonneg zero_le_one hm0.le) hp1 J Y
    (fun j => Kl j.1 j.2.1) (fun j => τ / (8 * Kl j.1 j.2.1)) (fun j => 4 * Kl j.1 j.2.1)
    (fun _ => N * τ) (fun j => V j.1 j.2.1) hYh hYL hmean hvar
    (fun j _ => hVpsd j.1 j.2.1)
    (fun j _ => by
      linarith [hKl1 j.1 j.2.1])
    (fun j _ => hVv j.1 j.2.1)
    (fun j _ => by
      have : 0 < Kl j.1 j.2.1 := by linarith [hKl1 j.1 j.2.1]
      positivity)
    (fun j _ => by
      have : 0 < Kl j.1 j.2.1 := by linarith [hKl1 j.1 j.2.1]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith [hKl1 j.1 j.2.1, hτ1])
    (fun _ _ => by
      positivity) N hN'
  refine ⟨s, hs, fun ν x => ?_⟩
  have hforms : ∀ l < Lb, ∀ z, |∑ k, hermitianForm (B ν l (s k)) z| ≤ N * τ * sqNorm z := by
    intro l hl' z
    have hmem : ∀ σ : Bool, (ν, l, σ) ∈ J := fun σ =>
      mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr hl', mem_univ _⟩⟩
    have h1 : ∑ k, hermitianForm (B ν l (s k)) z ≤ N * τ * sqNorm z := by
      have h := hermitianForm_mono (hle _ (hmem true)) z
      rw [hermitianForm_sum, hermitianForm_smul, hermitianForm_one] at h
      exact h
    have h2 : ∑ k, hermitianForm (-B ν l (s k)) z ≤ N * τ * sqNorm z := by
      have h := hermitianForm_mono (hle _ (hmem false)) z
      rw [hermitianForm_sum, hermitianForm_smul, hermitianForm_one] at h
      exact h
    simp only [hermitianForm_neg, sum_neg_distrib] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  set Δ : Matrix ι ι ℂ := ((E.card / N : ℝ) : ℂ) • ∑ k, normalizedMatrix (lam ν) (A ν (s k)) -
    coordinateProjection (positiveSet (lam ν)) with hΔ
  have hΔh : Δ.IsHermitian :=
    (isHermitian_ofReal_smul_matrix (isHermitian_finset_sum _ _ fun k _ =>
      isHermitian_normalizedMatrix (hA ν (s k) (hs k)).isHermitian) _).sub
      (isHermitian_coordinateProjection _)
  have hformΔ : ∀ y, hermitianForm Δ y = (E.card / N : ℝ) *
      ∑ k, hermitianForm (A ν (s k)) (scaleVector (inverseRoot (lam ν)) y) -
        sqNorm (restrictVector (positiveSet (lam ν)) y) := by
    intro y
    rw [hΔ, hermitianForm_sub, hermitianForm_smul, hermitianForm_sum,
      hermitianForm_coordinateProjection]
    simp only [hermitianForm_normalizedMatrix]
  have hsupp : ∀ y, hermitianForm Δ y =
      hermitianForm Δ (restrictVector (positiveSet (lam ν)) y) := by
    intro y
    rw [hformΔ, hformΔ, scaleVector_inverseRoot_restrictVector, restrictVector_restrictVector,
      inter_self]
  have hband : ∀ l < Lb, ∀ z,
      |hermitianForm Δ (restrictVector (upperSet (lam ν) (g ν) l) z) -
        hermitianForm Δ (restrictVector (upperSet (lam ν) (g ν) (l + 1)) z)| ≤ τ * sqNorm z := by
    intro l hl' z
    have hRp : restrictVector (positiveSet (lam ν)) (restrictVector (upperSet (lam ν) (g ν) l) z) =
        restrictVector (upperSet (lam ν) (g ν) l) z :=
      restrictVector_of_subset (upperSet_subset_positiveSet (hg ν) l) z
    have hQp : restrictVector (positiveSet (lam ν))
        (restrictVector (upperSet (lam ν) (g ν) (l + 1)) z) =
          restrictVector (upperSet (lam ν) (g ν) (l + 1)) z :=
      restrictVector_of_subset (upperSet_subset_positiveSet (hg ν) (l + 1)) z
    have hRQ : restrictVector (upperSet (lam ν) (g ν) l)
        (restrictVector (upperSet (lam ν) (g ν) (l + 1)) z) =
          restrictVector (upperSet (lam ν) (g ν) (l + 1)) z :=
      restrictVector_of_subset (upperSet_succ_subset (hg ν) l) z
    set R := restrictVector (upperSet (lam ν) (g ν) l) z with hR
    set Q := restrictVector (upperSet (lam ν) (g ν) (l + 1)) z with hQ
    have hk : ∀ k, hermitianForm (B ν l (s k)) z =
        E.card * hermitianForm (A ν (s k)) (scaleVector (inverseRoot (lam ν)) R) - sqNorm R -
          (E.card * hermitianForm (A ν (s k)) (scaleVector (inverseRoot (lam ν)) Q) -
            sqNorm Q) := fun k => by
      change hermitianForm (bandMatrix (lam ν) (g ν) l E.card (A ν (s k))) z = _
      rw [hermitianForm_bandMatrix, hermitianForm_deviationMatrix (hg ν),
        hermitianForm_deviationMatrix (hg ν), ← hQ, hRQ, ← hR]
    have hS : ∑ k, hermitianForm (B ν l (s k)) z =
        E.card * ∑ k, hermitianForm (A ν (s k)) (scaleVector (inverseRoot (lam ν)) R) -
          E.card * ∑ k, hermitianForm (A ν (s k)) (scaleVector (inverseRoot (lam ν)) Q) -
            N * sqNorm R + N * sqNorm Q := by
      rw [sum_congr rfl fun k _ => hk k]
      simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hdiff : hermitianForm Δ R - hermitianForm Δ Q =
        (∑ k, hermitianForm (B ν l (s k)) z) / N := by
      rw [hS, hformΔ, hformΔ, hRp, hQp]
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hNr, div_le_iff₀ hNr]
    have := hforms l hl' z
    linarith
  have hmain := abs_hermitianForm_le_of_bands (lam := lam ν) hΔh (hg ν) (hgap ν) (hLb ν) hsupp
    hτ.le hband (scaleVector (fun i => Real.sqrt (lam ν i)) x)
  rw [hformΔ, scaleVector_inverseRoot_sqrt, restrictVector_scaleVector_sqrt (hl ν),
    sqNorm_scaleVector_sqrt (hl ν)] at hmain
  have hrestr : ∀ k, hermitianForm (A ν (s k)) (restrictVector (positiveSet (lam ν)) x) =
      hermitianForm (A ν (s k)) x := fun k =>
    (hermitianForm_eq_restrict_positiveSet (hA ν) (hb ν) (hl ν) (hsum ν) (hs k) x).symm
  simp only [hrestr] at hmain
  exact hmain

end B0156
