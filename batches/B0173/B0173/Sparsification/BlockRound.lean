module

public import B0173.Sparsification.BlockStep

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {v : ℕ}

def bandRelativeBound (ω ℓ K r₀ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 2 * ω * ℓ else ω * (2 * K ^ 2) * (2 ^ j * r₀)⁻¹

theorem bandRelativeBound_nonneg {ω ℓ K r₀ : ℝ} (hω : 0 ≤ ω) (hℓ : 0 ≤ ℓ) (hr : 0 < r₀) (j : ℕ) :
    0 ≤ bandRelativeBound ω ℓ K r₀ j := by
  unfold bandRelativeBound
  split_ifs <;> positivity

theorem dyadicBand_lt {r₀ t : ℝ} (hr : 0 < r₀) {Lb : ℕ} (hLb : 1 ≤ Lb) (ht : t < 2 ^ Lb * r₀) :
    dyadicBand r₀ t < Lb := by
  unfold dyadicBand
  rcases Nat.eq_zero_or_pos ⌊t / r₀⌋₊ with h | h
  · rw [h, Nat.log_zero_right]
    omega
  · refine Nat.log_lt_of_lt_pow h.ne' ?_
    have h1 : (⌊t / r₀⌋₊ : ℝ) ≤ t / r₀ := Nat.floor_le (by
      by_contra hn
      push Not at hn
      rw [Nat.floor_of_nonpos hn.le] at h
      exact lt_irrefl 0 h)
    have h2 : t / r₀ < 2 ^ Lb := by rw [div_lt_iff₀ hr]; exact ht
    exact_mod_cast h1.trans_lt h2

theorem posSemidef_relative_term_le {s : Fin v → ℝ} {K : ℝ} (hsK : ∀ i, s i ^ 2 ≤ K ^ 2)
    {x : Matrix (Fin v) (Fin v) ℝ} (hx0 : ∀ i j, 0 ≤ x i j) {ω : ℝ} (hωx : ∀ i j, x i j ≤ ω)
    (e : supportPairs x) :
    (((ω * (2 * K ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin v → Fin 2) (Fin v → Fin 2) ℂ) -
      pairTerm s x e).PosSemidef := by
  have hij : e.1.1 ≠ e.1.2 := (mem_filter.1 e.2).2.1
  have h1 := (posSemidef_smul_one_sub_biasedPairOperator s hij).smul
    (Complex.zero_le_real.2 (hx0 e.1.1 e.1.2))
  have hc : 0 ≤ ω * (2 * K ^ 2) - x e.1.1 e.1.2 * (s e.1.1 ^ 2 + s e.1.2 ^ 2) := by
    have h2 := hωx e.1.1 e.1.2
    have h3 := hsK e.1.1
    have h4 := hsK e.1.2
    have h5 := hx0 e.1.1 e.1.2
    nlinarith [sq_nonneg (s e.1.1), sq_nonneg (s e.1.2)]
  have h2 := (PosSemidef.one (n := Fin v → Fin 2) (R := ℂ)).smul (Complex.zero_le_real.2 hc)
  have := h1.add h2
  have e1 : ((x e.1.1 e.1.2 : ℝ) : ℂ) • ((((s e.1.1) ^ 2 + (s e.1.2) ^ 2 : ℝ) : ℂ) •
      (1 : Matrix (Fin v → Fin 2) (Fin v → Fin 2) ℂ) - biasedPairOperator s e.1.1 e.1.2) +
      (((ω * (2 * K ^ 2) - x e.1.1 e.1.2 * (s e.1.1 ^ 2 + s e.1.2 ^ 2) : ℝ) : ℂ) •
        (1 : Matrix (Fin v → Fin 2) (Fin v → Fin 2) ℂ)) =
      ((ω * (2 * K ^ 2) : ℝ) : ℂ) • 1 - pairTerm s x e := by
    rw [pairTerm]
    push_cast
    module
  rwa [e1] at this

theorem posSemidef_leverage_term_le {s : Fin v → ℝ} {x : Matrix (Fin v) (Fin v) ℝ}
    (_hx0 : ∀ i j, 0 ≤ x i j) {ω : ℝ} (hω : 0 ≤ ω) (hωx : ∀ i j, x i j ≤ ω)
    {H0 : Matrix (Fin v → Fin 2) (Fin v → Fin 2) ℂ} (_hH0 : H0.PosSemidef)
    (hlow : (biasedHamiltonian s x - ((1 / 2 : ℝ) : ℂ) • H0).PosSemidef) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlev : ∀ i j, i ≠ j → x i j ≠ 0 → ((ℓ : ℂ) • H0 - biasedPairOperator s i j).PosSemidef)
    (e : supportPairs x) :
    (((2 * ω * ℓ : ℝ) : ℂ) • biasedHamiltonian s x - pairTerm s x e).PosSemidef := by
  have hij : e.1.1 ≠ e.1.2 := (mem_filter.1 e.2).2.1
  have hx : x e.1.1 e.1.2 ≠ 0 := (mem_filter.1 e.2).2.2
  have h1 := hlow.smul (Complex.zero_le_real.2 (by positivity : (0 : ℝ) ≤ 2 * ω * ℓ))
  have h2 := (hlev _ _ hij hx).smul (Complex.zero_le_real.2 hω)
  have h3 := (posSemidef_biasedPairOperator s e.1.1 e.1.2).smul
    (Complex.zero_le_real.2 (sub_nonneg.2 (hωx e.1.1 e.1.2)))
  have := (h1.add h2).add h3
  have e1 : ((2 * ω * ℓ : ℝ) : ℂ) • (biasedHamiltonian s x - ((1 / 2 : ℝ) : ℂ) • H0) +
      (ω : ℂ) • ((ℓ : ℂ) • H0 - biasedPairOperator s e.1.1 e.1.2) +
      ((ω - x e.1.1 e.1.2 : ℝ) : ℂ) • biasedPairOperator s e.1.1 e.1.2 =
      ((2 * ω * ℓ : ℝ) : ℂ) • biasedHamiltonian s x - pairTerm s x e := by
    rw [pairTerm]
    push_cast
    module
  rwa [e1] at this

theorem exists_block_round {m : ℕ} (s : Fin m → Fin v → ℝ) {K : ℝ}
    (hsK : ∀ ν i, s ν i ^ 2 ≤ K ^ 2) {x : Matrix (Fin v) (Fin v) ℝ} (hx0 : ∀ i j, 0 ≤ x i j)
    {ω : ℝ} (hω : 0 ≤ ω) (hωx : ∀ i j, x i j ≤ ω)
    (H0 : Fin m → Matrix (Fin v → Fin 2) (Fin v → Fin 2) ℂ) (hH0 : ∀ ν, (H0 ν).PosSemidef)
    (hlow : ∀ ν, (biasedHamiltonian (s ν) x - ((1 / 2 : ℝ) : ℂ) • H0 ν).PosSemidef)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlev : ∀ ν i j, i ≠ j → x i j ≠ 0 →
      ((ℓ : ℂ) • H0 ν - biasedPairOperator (s ν) i j).PosSemidef)
    {r₀ : ℝ} (hr : 0 < r₀) {Lb : ℕ} (hLb : 1 ≤ Lb)
    (htop : ∀ ν k, (posSemidef_biasedHamiltonian (s ν) hx0).1.eigenvalues k < 2 ^ Lb * r₀)
    {η : ℝ} (hη : 0 < η) (q : ℕ → ℕ)
    (hsum : ∑ ν : Fin m, ∑ j ∈ range Lb, (2 * q j + 1 : ℝ) ^ (q j + 1) *
      ((9 * bandRelativeBound ω ℓ K r₀ j) ^ (q j + 1) *
        eigenvalueCount (hH0 ν).1 (2 ^ (j + 2) * r₀)) / η ^ (2 * q j + 2) < 1) :
    ∃ x₁ : Matrix (Fin v) (Fin v) ℝ, (∀ i j, 0 ≤ x₁ i j) ∧ (∀ i j, x i j = 0 → x₁ i j = 0) ∧
      (∀ i j, x₁ i j ≤ 2 * x i j) ∧ 2 * supportCount x₁ ≤ supportCount x ∧
      ∀ ν, (biasedHamiltonian (s ν) x₁ - ((1 - (2 * Real.sqrt Lb + 1) * η : ℝ) : ℂ) •
          biasedHamiltonian (s ν) x).PosSemidef ∧
        (((1 + (2 * Real.sqrt Lb + 1) * η : ℝ) : ℂ) • biasedHamiltonian (s ν) x -
          biasedHamiltonian (s ν) x₁).PosSemidef := by
  set Fs := supportPairs x
  have hHp : ∀ ν, (biasedHamiltonian (s ν) x).PosSemidef := fun ν =>
    posSemidef_biasedHamiltonian (s ν) hx0
  set band := dyadicBand r₀
  have hband : ∀ ν k, 0 < (hHp ν).1.eigenvalues k →
      band ((hHp ν).1.eigenvalues k) < Lb := fun ν k _ => dyadicBand_lt hr hLb (htop ν k)
  have hX : ∀ ν e, (pairTerm (s ν) x e).PosSemidef := fun ν e => posSemidef_pairTerm (s ν) hx0 e
  have hHX : ∀ ν, biasedHamiltonian (s ν) x = ∑ e, pairTerm (s ν) x e := fun ν =>
    biasedHamiltonian_eq_sum_pairTerm (s ν) x
  set bad : Fin m × Fin Lb → Finset (Fs → Bool) := fun p => univ.filter fun σ =>
    η ^ (2 * q p.2 + 2) ≤ (trace (signedSum (bandTerm (hHp p.1).1 (pairTerm (s p.1) x) band p.2)
      σ ^ (2 * q p.2 + 2))).re with hbad
  have hflip : ∀ p σ, σ ∈ bad p → (fun e => !σ e) ∈ bad p := by
    intro p σ h
    simp only [hbad, mem_filter, mem_univ, true_and] at h ⊢
    rw [trace_signedSum_flip_pow]
    exact h
  have hκ : ∀ ν (j : ℕ) e, (((bandRelativeBound ω ℓ K r₀ j : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) -
      upperProjection (hHp ν).1 band j * relativeTerm (hHp ν).1 (pairTerm (s ν) x) e *
        upperProjection (hHp ν).1 band j).PosSemidef := by
    intro ν j e
    unfold relativeTerm bandRelativeBound
    split_ifs with hj
    · subst hj
      exact posSemidef_relative_le_of_le (hHp ν).1 (by positivity)
        (posSemidef_leverage_term_le hx0 hω hωx (hH0 ν) (hlow ν) hℓ (hlev ν) e) band
    · exact posSemidef_band_relative_le (hHp ν).1 hr (Nat.one_le_iff_ne_zero.2 hj)
        (by positivity) (posSemidef_relative_term_le (hsK ν) hx0 hωx e)
  have hcard : ∀ p : Fin m × Fin Lb, ((bad p).card : ℝ) ≤ Fintype.card (Fs → Bool) *
      ((2 * q p.2 + 1 : ℝ) ^ (q p.2 + 1) * ((9 * bandRelativeBound ω ℓ K r₀ p.2) ^ (q p.2 + 1) *
        eigenvalueCount (hH0 p.1).1 (2 ^ ((p.2 : ℕ) + 2) * r₀)) / η ^ (2 * q p.2 + 2)) := by
    rintro ⟨ν, ⟨j, hjLb⟩⟩
    have hH := (hHp ν).1
    have hPP : bandProjection hH band j * bandProjection hH band j = bandProjection hH band j := by
      rw [bandProjection_mul_bandProjection, ite_eq_left rfl]
    have hsP := (sum_conj_relativeTerm hH (pairTerm (s ν) x) (hHX ν)
      (bandProjection_mul_rangeProjection hH band j)
      (rangeProjection_mul_bandProjection hH band j)).trans hPP
    have hsU := (sum_conj_relativeTerm hH (pairTerm (s ν) x) (hHX ν)
      (upperProjection_mul_rangeProjection hH band j)
      (rangeProjection_mul_upperProjection hH band j)).trans (upperProjection_mul_self hH band j)
    have h1 := card_bad_le_of_bands (conjTranspose_bandProjection hH band j)
      (conjTranspose_upperProjection hH band j) hPP (upperProjection_mul_self hH band j)
      (bandProjection_mul_upperProjection hH band j) (upperProjection_mul_bandProjection hH band j)
      (posSemidef_one_sub_bandProjection hH band j) (posSemidef_one_sub_upperProjection hH band j)
      (fun e => posSemidef_conj (hX ν e) (conjTranspose_inverseSquareRoot hH)) hsP hsU
      (fun e => rfl) (fun e => isHermitian_bandTerm hH _ band (hX ν) j e)
      (bandRelativeBound_nonneg hω hℓ hr j) (hκ ν j) hη (q j)
    have h2 := re_trace_bandProjection_le hH hr j
    have h3 := eigenvalueCount_le_of_posSemidef_sub hH (hH0 ν).1 (by norm_num : (0 : ℝ) < 1 / 2)
      (hlow ν) (2 ^ (j + 1) * r₀)
    have h4 : (2 : ℝ) ^ (j + 1) * r₀ / (1 / 2) = 2 ^ (j + 2) * r₀ := by ring
    rw [h4] at h3
    have h5 : (trace (bandProjection hH band j)).re ≤
        eigenvalueCount (hH0 ν).1 (2 ^ (j + 2) * r₀) := h2.trans (by exact_mod_cast h3)
    have hpos : 0 < η ^ (2 * q j + 2) := by positivity
    simp only [hbad]
    rw [mul_div_assoc', le_div_iff₀ hpos]
    have hk0 := bandRelativeBound_nonneg (K := K) hω hℓ hr j
    have : (2 * q j + 1 : ℝ) ^ (q j + 1) * Fintype.card (Fs → Bool) *
        ((9 * bandRelativeBound ω ℓ K r₀ j) ^ (q j + 1) *
          (trace (bandProjection hH band j)).re) ≤
        (2 * q j + 1 : ℝ) ^ (q j + 1) * Fintype.card (Fs → Bool) *
        ((9 * bandRelativeBound ω ℓ K r₀ j) ^ (q j + 1) *
          eigenvalueCount (hH0 ν).1 (2 ^ (j + 2) * r₀)) := by
      gcongr
    calc _ ≤ _ := h1
      _ ≤ _ := this
      _ = _ := by ring
  have htotal : ∑ p : Fin m × Fin Lb, ((bad p).card : ℝ) < Fintype.card (Fs → Bool) := by
    refine (sum_le_sum fun p _ => hcard p).trans_lt ?_
    rw [← mul_sum, Fintype.sum_prod_type]
    have hc : (0 : ℝ) < Fintype.card (Fs → Bool) := by exact_mod_cast Fintype.card_pos
    have e : ∑ ν : Fin m, ∑ j : Fin Lb, (2 * q j + 1 : ℝ) ^ (q j + 1) *
        ((9 * bandRelativeBound ω ℓ K r₀ j) ^ (q j + 1) *
          eigenvalueCount (hH0 ν).1 (2 ^ ((j : ℕ) + 2) * r₀)) / η ^ (2 * q j + 2) =
        ∑ ν : Fin m, ∑ j ∈ range Lb, (2 * q j + 1 : ℝ) ^ (q j + 1) *
          ((9 * bandRelativeBound ω ℓ K r₀ j) ^ (q j + 1) *
            eigenvalueCount (hH0 ν).1 (2 ^ (j + 2) * r₀)) / η ^ (2 * q j + 2) :=
      sum_congr rfl fun ν _ => Fin.sum_univ_eq_sum_range
        (fun j => (2 * q j + 1 : ℝ) ^ (q j + 1) * ((9 * bandRelativeBound ω ℓ K r₀ j) ^ (q j + 1) *
          eigenvalueCount (hH0 ν).1 (2 ^ (j + 2) * r₀)) / η ^ (2 * q j + 2)) Lb
    rw [e]
    calc (Fintype.card (Fs → Bool) : ℝ) * _ < Fintype.card (Fs → Bool) * 1 :=
          mul_lt_mul_of_pos_left hsum hc
      _ = _ := mul_one _
  obtain ⟨σ, hσ, hhalf⟩ := exists_good_signs bad hflip htotal
  refine ⟨roundWeight x σ, fun i j => ?_, fun i j h => ?_, fun i j => ?_, ?_, fun ν => ?_⟩
  · unfold roundWeight
    split_ifs <;> first | exact le_rfl | linarith [hx0 i j]
  · exact roundWeight_eq_zero_of_notMem x σ fun hm => (mem_filter.1 hm).2.2 h
  · unfold roundWeight
    split_ifs <;> first | exact le_rfl | linarith [hx0 i j]
  · have h1 := supportCount_roundWeight_le x σ
    rw [Fintype.card_coe, card_supportPairs] at hhalf
    exact (Nat.mul_le_mul_left 2 h1).trans hhalf
  · have hgood : ∀ j < Lb, ∀ k, |(isHermitian_signedSum (isHermitian_bandTerm (hHp ν).1
        (pairTerm (s ν) x) band (hX ν) j) σ).eigenvalues k| < η := by
      intro j hj k
      have hn := hσ (ν, ⟨j, hj⟩)
      simp only [hbad, mem_filter, mem_univ, true_and] at hn
      exact abs_eigenvalues_lt_of_not_le _ hη (q j) hn k
    obtain ⟨h1, h2⟩ := signedSum_sandwich (hHp ν).1 (pairTerm (s ν) x) band (hband ν) (hX ν)
      (hHX ν) (hHp ν) hLb hη σ hgood
    rw [biasedHamiltonian_roundWeight]
    constructor
    · have e : biasedHamiltonian (s ν) x + signedSum (pairTerm (s ν) x) σ -
          ((1 - (2 * Real.sqrt Lb + 1) * η : ℝ) : ℂ) • biasedHamiltonian (s ν) x =
          signedSum (pairTerm (s ν) x) σ + (((2 * Real.sqrt Lb + 1) * η : ℝ) : ℂ) •
            biasedHamiltonian (s ν) x := by
        push_cast
        module
      rw [e]
      exact h2
    · have e : ((1 + (2 * Real.sqrt Lb + 1) * η : ℝ) : ℂ) • biasedHamiltonian (s ν) x -
          (biasedHamiltonian (s ν) x + signedSum (pairTerm (s ν) x) σ) =
          (((2 * Real.sqrt Lb + 1) * η : ℝ) : ℂ) • biasedHamiltonian (s ν) x -
            signedSum (pairTerm (s ν) x) σ := by
        push_cast
        module
      rw [e]
      exact h1

end

end B0173
