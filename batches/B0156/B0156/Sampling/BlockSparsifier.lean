module

public import B0156.Sampling.BlockSampling

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

lemma one_lt_log_four_mul (k ℓ : ℕ) : 1 < Real.log (4 * (k + 1) * (ℓ + 1)) := by
  have hk : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hl : (1 : ℝ) ≤ ℓ + 1 := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have h4 : (4 : ℝ) ≤ 4 * (k + 1) * (ℓ + 1) := by nlinarith
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  linarith

lemma samplingTerm_le_exp {X D τ L4 M : ℝ} {N : ℕ} (hD : 0 ≤ D) (hDM : D ≤ Real.exp M)
    (hL4 : 1 ≤ L4) (hM : 0 ≤ M) (hN : 32 * max 1 X * (L4 + M) ≤ N * τ ^ 2) :
    samplingTerm X D τ N ≤ Real.exp (-L4) := by
  have hK : 1 ≤ max 1 X := le_max_left _ _
  have h32 : 32 * max 1 X ≤ N * τ ^ 2 := le_trans (by nlinarith) hN
  refine (samplingTerm_le hD h32).trans ?_
  have ht : L4 + M ≤ N * τ ^ 2 / (32 * max 1 X) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc D * Real.exp (-(N * τ ^ 2 / (32 * max 1 X))) ≤ Real.exp M * Real.exp (-(L4 + M)) :=
        mul_le_mul hDM (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-L4) := by
        rw [← Real.exp_add]
        congr 1
        ring

lemma one_add_two_mul_sqrt_sq_le (ℓ : ℕ) :
    (1 + 2 * Real.sqrt (ℓ + 1)) ^ 2 ≤ 9 * (ℓ + 1) := by
  have h0 : (0 : ℝ) ≤ ℓ + 1 := by positivity
  have hr := Real.sq_sqrt h0
  have hs0 := Real.sqrt_nonneg ((ℓ : ℝ) + 1)
  have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have h1 : 1 ≤ Real.sqrt (ℓ + 1) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) hs0]

lemma hermitianForm_exchangeTerm {v : ℕ} (s : Fin v → ℝ) {T : Fin v × Fin v} (hT : T.1 ≠ T.2)
    (ψ : Config v → ℂ) : hermitianForm (exchangeTerm s T) ψ = exchangeEnergy s ψ T.1 T.2 :=
  expectation_exchangeTerm s hT ψ

theorem exists_block_sparsifier {v k : ℕ} (hv : 0 < v) (L : Finset (Fin v)) {K C : ℝ}
    (hK : 1 ≤ K) (hCB : ComparisonBound v K C) (hC : 0 < C) (α β : Fin k → ℝ)
    (hαβ : ∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) (E : Finset (Fin v × Fin v))
    (hE : ∀ T ∈ E, T.1 ∈ L ∧ T.2 ∉ L) (hEne : E.Nonempty) (w₀ : Fin v × Fin v → ℝ)
    (hw₀ : ∀ T ∈ E, 0 ≤ w₀ T ∧ w₀ T ≤ 2) {γ : ℝ} (hγ : 0 < γ)
    (hconn : ∀ f, γ / v * energy (completeWeight v) f ≤ energy (symmetricWeight E w₀) f)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {ℓ : ℕ} (hℓ : 32 * C * K ^ 2 * E.card < 2 ^ ℓ * γ) :
    ∃ w, IsSimultaneousSparsifier (fun ν => twoValued L (α ν) (β ν)) E w₀ w ε ∧
      (supportCard E w : ℝ) ≤ 288 * (ℓ + 1) *
        (max 1 (32 * C * K ^ 2 * E.card / γ) * Real.log (4 * (k + 1) * (ℓ + 1)) +
          (6 * max 1 (32 * C * K ^ 2 * E.card / γ) + 4 * 2 ^ ℓ) * Real.log (v + 1)) /
            ε ^ 2 + 1 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Fin k → Fin v → ℝ, s = fun ν => twoValued L (α ν) (β ν) := ⟨_, rfl⟩
  rw [← hs]
  have hdist : ∀ T ∈ E, T.1 ≠ T.2 := fun T hT h => (hE T hT).2 (h ▸ (hE T hT).1)
  have hw0 : ∀ T ∈ E, 0 ≤ w₀ T := fun T hT => (hw₀ T hT).1
  have hsν : ∀ ν, s ν = twoValued L (α ν) (β ν) := fun ν => by rw [hs]
  have hsL : ∀ ν, ∀ i ∈ L, s ν i = α ν := fun ν i hi => by
    rw [hsν, twoValued, ite_eq_left hi]
  have hsR : ∀ ν, ∀ i ∉ L, s ν i = β ν := fun ν i hi => by
    rw [hsν, twoValued, ite_eq_right hi]
  have hsq : ∀ ν i, s ν i ^ 2 ≤ K ^ 2 := fun ν i => by
    by_cases hi : i ∈ L
    · rw [hsL ν i hi]
      exact pow_le_pow_left₀ (by linarith [(hαβ ν).1]) (hαβ ν).2.1 2
    · rw [hsR ν i hi]
      exact pow_le_pow_left₀ (by linarith [(hαβ ν).2.2.1]) (hαβ ν).2.2.2 2
  obtain ⟨A, hAdef⟩ : ∃ A : Fin k → Operator v, A = fun ν => exchangeSum (s ν) E w₀ := ⟨_, rfl⟩
  have hAν : ∀ ν, A ν = exchangeSum (s ν) E w₀ := fun ν => by rw [hAdef]
  have hAh : ∀ ν, (A ν).IsHermitian := fun ν => by
    rw [hAν]
    exact isHermitian_exchangeSum _ _ _
  have hApsd : ∀ ν, (A ν).PosSemidef := fun ν => by
    rw [hAν]
    exact posSemidef_exchangeSum _ hdist hw0
  have hform : ∀ ν ψ, (star ψ ⬝ᵥ (A ν *ᵥ ψ)).re = exchangeForm (s ν) E w₀ ψ := fun ν ψ => by
    rw [hAν]
    exact expectation_exchangeSum (s ν) hdist w₀ ψ
  have hsymw := isWeight_symmetricWeight hdist hw0
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = γ / (4 * C) := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    positivity
  have hker : ∀ ν (j : ℕ), A ν *ᵥ kernelVector L (α ν) (β ν) j = 0 := fun ν j => by
    refine (hApsd ν).dotProduct_mulVec_zero_iff.mp ?_
    have h0 : exchangeForm (s ν) E w₀ (kernelVector L (α ν) (β ν) j) = 0 := by
      refine sum_eq_zero fun T hT => ?_
      rw [hsν, exchangeEnergy_kernelVector (by linarith [(hαβ ν).1])
        (by linarith [(hαβ ν).2.2.1]) j (hE T hT).1 (hE T hT).2, mul_zero]
    refine Complex.ext ?_ ?_
    · rw [hform, h0, Complex.zero_re]
    · rw [Complex.zero_im]
      exact im_star_dotProduct_mulVec_self (hAh ν) _
  have hgapν : ∀ ν i, (hAh ν).eigenvalues i = 0 ∨ g ≤ (hAh ν).eigenvalues i := fun ν =>
    eigenvalues_eq_zero_or_le (hAh ν) fun y hy => by
      have horth : ∀ j, ∑ U : Config v, (if U.card = j then
          ((1 / (α ν ^ leftCount L U * β ν ^ rightCount L U) : ℝ) : ℂ) * y U else 0) = 0 :=
        fun j => by
          rw [← star_kernelVector_dotProduct]
          exact hy _ (hker ν j)
      have h := gap_of_comparisonBound L (s ν) hCB hC.le hv (hαβ ν).1 (hαβ ν).2.1
        (hαβ ν).2.2.1 (hαβ ν).2.2.2 (hsL ν) (hsR ν) hsymw hγ.le hconn y horth
      rw [sum_sum_symmetricWeight_exchangeEnergy] at h
      rw [hform, hg, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
  have hl : ∀ ν i, 0 ≤ (hAh ν).eigenvalues i := fun ν i => by
    rcases hgapν ν i with h | h
    · exact h.ge
    · linarith
  have hup : ∀ ν i, (hAh ν).eigenvalues i ≤ 8 * K ^ 2 * E.card := fun ν =>
    eigenvalues_le_of_form_le (hAh ν) fun y => by
      rw [hform]
      unfold exchangeForm
      calc ∑ T ∈ E, w₀ T * exchangeEnergy (s ν) y T.1 T.2 ≤
            ∑ _T ∈ E, 2 * (4 * K ^ 2 * ∑ U, Complex.normSq (y U)) :=
            sum_le_sum fun T hT => mul_le_mul (hw₀ T hT).2
              (exchangeEnergy_le_mul_sum _ (hsq ν) y _ _) (exchangeEnergy_nonneg _ _ _ _)
              (by norm_num)
        _ = _ := by
            rw [sum_const, nsmul_eq_mul]
            ring
  have h8 : 8 * K ^ 2 * E.card < 2 ^ ℓ * g := by
    rw [hg, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith
  have hLb : ∀ ν i, (hAh ν).eigenvalues i < 2 ^ ℓ * g := fun ν i => (hup ν i).trans_lt h8
  have hband : ∀ ν (l : ℕ), ((bandSet ((hAh ν).eigenvalues) g l).card : ℝ) ≤
      Real.exp ((6 + 2 ^ (l + 2)) * Real.log (v + 1)) := fun ν l => by
    have hsub : bandSet ((hAh ν).eigenvalues) g l ⊆
        univ.filter fun U => (hAh ν).eigenvalues U ≤ 2 ^ (l + 1) * g := fun U hU => by
      rw [bandSet, mem_filter] at hU
      exact mem_filter.mpr ⟨mem_univ _, hU.2.2.le⟩
    have hm : 2 * C * (2 ^ (l + 1) * g) / γ < ((2 ^ l + 1 : ℕ) : ℝ) := by
      have e : 2 * C * (2 ^ (l + 1) * g) / γ = 2 ^ l := by
        rw [hg]
        field_simp
        ring
      rw [e]
      push_cast
      linarith
    have hcount := card_eigenvalues_le_of_comparisonBound L hCB hC hv (s ν) (hαβ ν).1
      (hαβ ν).2.1 (hαβ ν).2.2.1 (hαβ ν).2.2.2 (hsL ν) (hsR ν) hsymw hγ hconn (hAh ν)
      (fun ψ => le_of_eq (by rw [sum_sum_symmetricWeight_exchangeEnergy, hform])) hm
    have hpow : (((v + 1) ^ (2 + 4 * (2 ^ l + 1)) : ℕ) : ℝ) =
        Real.exp ((6 + 2 ^ (l + 2)) * Real.log (v + 1)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < ((v + 1) ^ (2 + 4 * (2 ^ l + 1)) : ℕ))]
      congr 1
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    rw [← hpow]
    exact_mod_cast (card_le_card hsub).trans hcount
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = max 1 (32 * C * K ^ 2 * E.card / γ) := ⟨_, rfl⟩
  obtain ⟨L4, hL4⟩ : ∃ L4 : ℝ, L4 = Real.log (4 * (k + 1) * (ℓ + 1)) := ⟨_, rfl⟩
  obtain ⟨Lv, hLv⟩ : ∃ Lv : ℝ, Lv = Real.log (v + 1) := ⟨_, rfl⟩
  rw [← hY, ← hL4, ← hLv]
  have hY1 : 1 ≤ Y := by
    rw [hY]
    exact le_max_left _ _
  have hL41 : 1 < L4 := by
    rw [hL4]
    exact one_lt_log_four_mul k ℓ
  have hLv0 : 0 ≤ Lv := by
    rw [hLv]
    exact Real.log_nonneg (by linarith [(Nat.cast_nonneg v : (0 : ℝ) ≤ v)])
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ε / (1 + 2 * Real.sqrt (ℓ + 1)) := ⟨_, rfl⟩
  have hden : 0 < 1 + 2 * Real.sqrt (ℓ + 1) := by positivity
  have hτ0 : 0 < τ := by
    rw [hτ]
    positivity
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one hden]
    have := Real.sqrt_nonneg ((ℓ : ℝ) + 1)
    linarith
  have hτε : τ * (1 + 2 * Real.sqrt (ℓ + 1)) = ε := by
    rw [hτ]
    field_simp
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 32 * (Y * L4 + (6 * Y + 4 * 2 ^ ℓ) * Lv) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    have : 0 ≤ (6 * Y + 4 * 2 ^ ℓ) * Lv := mul_nonneg (by positivity) hLv0
    nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈Q / τ ^ 2⌉₊ := ⟨_, rfl⟩
  have hNQ : Q ≤ N * τ ^ 2 := by
    rw [← div_le_iff₀ (by positivity), hN]
    exact Nat.le_ceil _
  have hN0 : 0 < N := by
    rw [hN]
    exact Nat.ceil_pos.mpr (by positivity)
  have hX : ∀ l ∈ range ℓ, 32 * max 1 (E.card * (8 * K ^ 2) / (2 ^ l * g)) *
      (L4 + (6 + 2 ^ (l + 2)) * Lv) ≤ N * τ ^ 2 := fun l hlr => by
    have hlt : l < ℓ := mem_range.mp hlr
    set X0 := 32 * C * K ^ 2 * E.card / γ with hX0
    have hXl : E.card * (8 * K ^ 2) / (2 ^ l * g) = X0 / 2 ^ l := by
      rw [hX0, hg]
      field_simp
      ring
    rw [hXl]
    have h2l : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
    have hX0Y : X0 ≤ Y := by
      rw [hY]
      exact le_max_right _ _
    have hX0lt : X0 < 2 ^ ℓ := by
      rw [hX0, div_lt_iff₀ hγ]
      linarith
    have hpow : (2 : ℝ) ^ l ≤ 2 ^ ℓ := pow_le_pow_right₀ (by norm_num) hlt.le
    have hX0nn : 0 ≤ X0 := by
      rw [hX0]
      positivity
    have hKl : max 1 (X0 / 2 ^ l) ≤ Y := max_le hY1 (le_trans (div_le_self hX0nn h2l) hX0Y)
    have hKl2 : 2 ^ l * max 1 (X0 / 2 ^ l) ≤ 2 ^ ℓ := by
      rcases le_total 1 (X0 / 2 ^ l) with h | h
      · rw [max_eq_right h, mul_div_cancel₀ _ (by positivity)]
        exact hX0lt.le
      · rw [max_eq_left h, mul_one]
        exact hpow
    have hKl0 : 0 ≤ max 1 (X0 / 2 ^ l) := le_trans zero_le_one (le_max_left _ _)
    have e4 : (2 : ℝ) ^ (l + 2) = 4 * 2 ^ l := by ring
    rw [e4]
    refine le_trans ?_ hNQ
    rw [hQ]
    have h1 : max 1 (X0 / 2 ^ l) * L4 ≤ Y * L4 := mul_le_mul_of_nonneg_right hKl (by linarith)
    have h2 : max 1 (X0 / 2 ^ l) * (6 * Lv) ≤ Y * (6 * Lv) :=
      mul_le_mul_of_nonneg_right hKl (by linarith)
    have h3 : 4 * (2 ^ l * max 1 (X0 / 2 ^ l)) * Lv ≤ 4 * 2 ^ ℓ * Lv :=
      mul_le_mul_of_nonneg_right (by linarith) hLv0
    nlinarith
  have hterm : ∀ ν, ∀ l ∈ range ℓ, 2 * samplingTerm (E.card * (8 * K ^ 2) / (2 ^ l * g))
      (bandSet ((hAh ν).eigenvalues) g l).card τ N ≤ 2 * Real.exp (-L4) := fun ν l hl =>
    mul_le_mul_of_nonneg_left (samplingTerm_le_exp (Nat.cast_nonneg _)
      (by have h := hband ν l; rwa [← hLv] at h) hL41.le
      (mul_nonneg (by positivity) hLv0) (hX l hl)) (by norm_num)
  have hexp : Real.exp (-L4) = 1 / (4 * (k + 1) * (ℓ + 1)) := by
    rw [Real.exp_neg, hL4, Real.exp_log (by positivity), one_div]
  have hNsum : ∑ ν, ∑ l ∈ range ℓ, 2 * samplingTerm (E.card * (8 * K ^ 2) / (2 ^ l * g))
      (bandSet ((hAh ν).eigenvalues) g l).card τ N < 1 := by
    calc _ ≤ ∑ _ν : Fin k, ∑ _l ∈ range ℓ, 2 * Real.exp (-L4) :=
          sum_le_sum fun ν _ => sum_le_sum fun l hl => hterm ν l hl
      _ = k * (ℓ * (2 * (1 / (4 * (k + 1) * (ℓ + 1))))) := by
          rw [sum_const, sum_const, card_range, card_univ, Fintype.card_fin, hexp]
          simp only [nsmul_eq_mul]
      _ < 1 := by
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
          rw [show (k : ℝ) * (ℓ * (2 * (1 / (4 * (k + 1) * (ℓ + 1))))) =
            2 * k * ℓ / (4 * (k + 1) * (ℓ + 1)) by ring, div_lt_one (by positivity)]
          nlinarith
  set U : Fin k → Matrix (Config v) (Config v) ℂ := fun ν =>
    ((hAh ν).eigenvectorUnitary : Matrix (Config v) (Config v) ℂ) with hUdef
  have hUU : ∀ ν, U ν * (U ν)ᴴ = 1 := fun ν => (unitary_mul_star (hAh ν))
  have hUU' : ∀ ν, (U ν)ᴴ * U ν = 1 := fun ν => (star_mul_unitary (hAh ν))
  set B : Fin k → Fin v × Fin v → Matrix (Config v) (Config v) ℂ := fun ν e =>
    (U ν)ᴴ * ((w₀ e : ℂ) • exchangeTerm (s ν) e) * U ν with hBdef
  have hBh : ∀ ν e, (B ν e).IsHermitian := fun ν e =>
    isHermitian_conjTranspose_mul_mul _ (isHermitian_ofReal_smul (isHermitian_exchangeTerm _ _) _)
  have hBform : ∀ ν, ∀ e ∈ E, ∀ x, hermitianForm (B ν e) x =
      w₀ e * exchangeEnergy (s ν) (U ν *ᵥ x) e.1 e.2 := fun ν e he x => by
    rw [hBdef]
    simp only
    rw [hermitianForm_conj, hermitianForm_smul, hermitianForm_exchangeTerm _ (hdist e he)]
  have hBpsd : ∀ ν, ∀ e ∈ E, (B ν e).PosSemidef := fun ν e he =>
    posSemidef_of_hermitianForm_nonneg (hBh ν e) fun x => by
      rw [hBform ν e he]
      exact mul_nonneg (hw0 e he) (exchangeEnergy_nonneg _ _ _ _)
  have hnormU : ∀ ν x, ∑ U' : Config v, Complex.normSq ((U ν *ᵥ x) U') =
      ∑ U' : Config v, Complex.normSq (x U') := fun ν x => by
    rw [← re_star_dotProduct_self, ← re_star_dotProduct_self, star_dotProduct_unitary (hUU' ν)]
  have hBle : ∀ ν, ∀ e ∈ E, B ν e ≤ ((8 * K ^ 2 : ℝ) : ℂ) • 1 := fun ν e he =>
    le_of_hermitianForm_le (hBh ν e) (isHermitian_ofReal_smul_matrix isHermitian_one _)
      fun x => by
        rw [hBform ν e he, hermitianForm_smul, hermitianForm_one]
        have h1 := exchangeEnergy_le_mul_sum (s ν) (hsq ν) (U ν *ᵥ x) e.1 e.2
        rw [hnormU] at h1
        have h2 := exchangeEnergy_nonneg (s ν) (U ν *ᵥ x) e.1 e.2
        unfold sqNorm
        nlinarith [mul_nonneg (sub_nonneg.mpr (hw₀ e he).2) h2]
  have hBsum : ∀ ν, ∑ e ∈ E, B ν e = diagonal fun i => ((hAh ν).eigenvalues i : ℂ) := fun ν => by
    rw [hBdef]
    simp only
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [show (∑ e ∈ E, (w₀ e : ℂ) • exchangeTerm (s ν) e) = A ν by rw [hAν]; rfl]
    exact conjTranspose_mul_mul_eigenvectorUnitary (hAh ν)
  obtain ⟨smp, hsmpE, hsmp⟩ := exists_sample_spectral hEne (fun ν => (hAh ν).eigenvalues)
    (fun _ => g) B (b := 8 * K ^ 2) (τ := τ) (Lb := ℓ) (N := N) hl (fun _ => hg0) hgapν hLb
    hBpsd (by positivity) hBle hBsum hτ0 hτ1 hN0 hNsum
  set w : Fin v × Fin v → ℝ := fun T => if T ∈ E then
    w₀ T * (E.card / N) * ((univ.filter fun t => smp t = T).card : ℝ) else 0 with hwdef
  have hwnn : ∀ T, 0 ≤ w T := fun T => by
    rw [hwdef]
    simp only
    split_ifs with hT
    · exact mul_nonneg (mul_nonneg (hw0 T hT) (by positivity)) (Nat.cast_nonneg _)
    · exact le_refl 0
  have hwE : ∀ T, T ∉ E → w T = 0 := fun T hT => by
    rw [hwdef]
    simp only
    rw [ite_eq_right hT]
  have hformw : ∀ ν ψ, exchangeForm (s ν) E w ψ =
      (E.card / N : ℝ) * ∑ t, w₀ (smp t) * exchangeEnergy (s ν) ψ (smp t).1 (smp t).2 := by
    intro ν ψ
    unfold exchangeForm
    rw [← sum_fiberwise_of_maps_to (fun t _ => hsmpE t) (fun t => w₀ (smp t) *
      exchangeEnergy (s ν) ψ (smp t).1 (smp t).2), mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have e : ∑ t ∈ univ.filter (fun t => smp t = T), w₀ (smp t) *
        exchangeEnergy (s ν) ψ (smp t).1 (smp t).2 =
        ∑ _t ∈ univ.filter (fun t => smp t = T), w₀ T * exchangeEnergy (s ν) ψ T.1 T.2 :=
      sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
    rw [e, sum_const, nsmul_eq_mul, hwdef]
    simp only
    rw [ite_eq_left hT]
    ring
  have hconv : ∀ ν ψ, (E.card / N : ℝ) * ∑ t, hermitianForm (B ν (smp t)) ((U ν)ᴴ *ᵥ ψ) =
      exchangeForm (s ν) E w ψ := by
    intro ν ψ
    rw [hformw]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [hBform ν _ (hsmpE t), mulVec_mulVec, hUU, one_mulVec]
  have hdiag : ∀ ν ψ, hermitianForm (diagonal fun i => ((hAh ν).eigenvalues i : ℂ))
      ((U ν)ᴴ *ᵥ ψ) = exchangeForm (s ν) E w₀ ψ := by
    intro ν ψ
    rw [← conjTranspose_mul_mul_eigenvectorUnitary (hAh ν), hermitianForm_conj, mulVec_mulVec]
    change hermitianForm (A ν) ((U ν * (U ν)ᴴ) *ᵥ ψ) = _
    rw [hUU, one_mulVec]
    exact hform ν ψ
  refine ⟨w, ⟨hwnn, hwE, fun ν ψ => ?_⟩, ?_⟩
  · have h := hsmp ν ((U ν)ᴴ *ᵥ ψ)
    rw [hconv, hdiag, hτε] at h
    obtain ⟨h1, h2⟩ := abs_le.mp h
    constructor <;> linarith
  · have hsupp : (E.filter fun T => w T ≠ 0) ⊆ univ.image smp := fun T hT => by
      obtain ⟨hTE, hwT⟩ := mem_filter.mp hT
      rw [hwdef] at hwT
      simp only [hTE, ↓reduceIte] at hwT
      have hne : (univ.filter fun t => smp t = T).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h0
        rw [h0, card_empty, Nat.cast_zero, mul_zero] at hwT
        exact hwT rfl
      obtain ⟨t, ht⟩ := hne
      exact mem_image.mpr ⟨t, mem_univ t, (mem_filter.mp ht).2⟩
    have hcard : (supportCard E w : ℝ) ≤ N := by
      unfold supportCard
      have := (card_le_card hsupp).trans (card_image_le.trans (by rw [card_univ,
        Fintype.card_fin]))
      exact_mod_cast this
    have hNle : (N : ℝ) ≤ Q / τ ^ 2 + 1 := by
      rw [hN]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hτsq : Q / τ ^ 2 = Q * (1 + 2 * Real.sqrt (ℓ + 1)) ^ 2 / ε ^ 2 := by
      rw [hτ, div_pow, div_div_eq_mul_div]
    have hsq9 := one_add_two_mul_sqrt_sq_le ℓ
    have hQε : Q * (1 + 2 * Real.sqrt (ℓ + 1)) ^ 2 / ε ^ 2 ≤ Q * (9 * (ℓ + 1)) / ε ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq9 hQ0.le) (by positivity)
    have e : Q * (9 * (ℓ + 1)) / ε ^ 2 = 288 * (ℓ + 1) *
        (Y * L4 + (6 * Y + 4 * 2 ^ ℓ) * Lv) / ε ^ 2 := by
      rw [hQ]
      ring
    linarith

end B0156
