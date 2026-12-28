module

public import B0173.Sparsification.BlockRound
public import B0173.Sparsification.BlockComparison
public import B0173.Spectrum.LayerCount
public import B0173.Classification.PositiveDefiniteUpperBound

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {v : ℕ}

def bandExponent (C : ℝ) (Λ j : ℕ) : ℕ := 2 * Λ * (⌊2 ^ (j + 3) * C⌋₊ + 1) + Λ

theorem bandExponent_succ_le {C : ℝ} (hC : 0 ≤ C) (Λ j : ℕ) :
    (bandExponent C Λ j + 1 : ℝ) ≤ 2 ^ j * (2 * Λ * (8 * C + 1) + Λ + 1) := by
  unfold bandExponent
  have h3 : (2 : ℝ) ^ (j + 3) * C = 2 ^ j * 8 * C := by rw [pow_add]; norm_num
  have h1 : (⌊2 ^ (j + 3) * C⌋₊ : ℝ) ≤ 2 ^ j * 8 * C :=
    (Nat.floor_le (by positivity)).trans h3.le
  have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  push_cast
  have hΛ : (0 : ℝ) ≤ Λ := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h1 hΛ
  have h5 := mul_le_mul_of_nonneg_left h2 hΛ
  nlinarith

theorem band_term_le {C κs η : ℝ} (hC : 0 ≤ C) {Λ j : ℕ}
    (hη : η ^ 2 = 36 * (2 * Λ * (8 * C + 1) + Λ + 1) * κs) (hη0 : 0 < η)
    {κ d : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ κs / 2 ^ j)
    (hd : d ≤ 2 ^ (2 * Λ * (⌊2 ^ (j + 3) * C⌋₊ + 1))) :
    (2 * bandExponent C Λ j + 1 : ℝ) ^ (bandExponent C Λ j + 1) *
      ((9 * κ) ^ (bandExponent C Λ j + 1) * d) / η ^ (2 * bandExponent C Λ j + 2) ≤
      ((2 : ℝ) ^ (Λ + 1))⁻¹ := by
  set q := bandExponent C Λ j with hq
  set B : ℝ := 2 * Λ * (8 * C + 1) + Λ + 1 with hB
  have hB0 : 0 ≤ B := by positivity
  have hr : (2 * q + 1 : ℝ) * (9 * κ) / η ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity), hη]
    have h1 := bandExponent_succ_le hC Λ j
    rw [← hq] at h1
    have h2 : κ * 2 ^ j ≤ κs := by rwa [le_div_iff₀ (by positivity)] at hκ
    calc (2 * q + 1 : ℝ) * (9 * κ) ≤ 2 * (q + 1) * (9 * κ) := by
          gcongr
          linarith
      _ ≤ 2 * (2 ^ j * B) * (9 * κ) := by gcongr
      _ = 18 * B * (κ * 2 ^ j) := by ring
      _ ≤ 18 * B * κs := by gcongr
      _ = 1 / 2 * (36 * B * κs) := by ring
  have hr0 : 0 ≤ (2 * q + 1 : ℝ) * (9 * κ) / η ^ 2 := by positivity
  have e : (2 * q + 1 : ℝ) ^ (q + 1) * ((9 * κ) ^ (q + 1) * d) / η ^ (2 * q + 2) =
      ((2 * q + 1 : ℝ) * (9 * κ) / η ^ 2) ^ (q + 1) * d := by
    rw [div_pow, mul_pow (2 * (q : ℝ) + 1) (9 * κ), ← pow_mul,
      show 2 * (q + 1) = 2 * q + 2 by ring]
    ring
  rw [e]
  have h3 : ((2 * q + 1 : ℝ) * (9 * κ) / η ^ 2) ^ (q + 1) ≤ (1 / 2) ^ (q + 1) :=
    pow_le_pow_left₀ hr0 hr _
  have hq1 : q + 1 = 2 * Λ * (⌊2 ^ (j + 3) * C⌋₊ + 1) + (Λ + 1) := by rw [hq, bandExponent]; ring
  have h4 : ((1 : ℝ) / 2) ^ (q + 1) * 2 ^ (2 * Λ * (⌊2 ^ (j + 3) * C⌋₊ + 1)) =
      ((2 : ℝ) ^ (Λ + 1))⁻¹ := by
    rw [hq1, pow_add, _root_.one_div_pow, _root_.one_div_pow]
    field_simp
  rcases le_or_gt 0 d with hd0 | hd0
  · calc ((2 * q + 1 : ℝ) * (9 * κ) / η ^ 2) ^ (q + 1) * d ≤ (1 / 2) ^ (q + 1) * d :=
          mul_le_mul_of_nonneg_right h3 hd0
      _ ≤ (1 / 2) ^ (q + 1) * 2 ^ (2 * Λ * (⌊2 ^ (j + 3) * C⌋₊ + 1)) := by gcongr
      _ = _ := h4
  · have : ((2 * q + 1 : ℝ) * (9 * κ) / η ^ 2) ^ (q + 1) * d ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hd0.le
    exact this.trans (by positivity)

theorem band_sum_lt_one {m Λ : ℕ} (hΛ : 2 * m * Λ ≤ 2 ^ Λ) {C κs η : ℝ} (hC : 0 ≤ C)
    (hη : η ^ 2 = 36 * (2 * Λ * (8 * C + 1) + Λ + 1) * κs) (hη0 : 0 < η) (κ : ℕ → ℝ)
    (d : Fin m → ℕ → ℝ) (hκ : ∀ j, 0 ≤ κ j ∧ κ j ≤ κs / 2 ^ j)
    (hd : ∀ ν j, d ν j ≤ 2 ^ (2 * Λ * (⌊2 ^ (j + 3) * C⌋₊ + 1))) :
    ∑ ν : Fin m, ∑ j ∈ range Λ, (2 * bandExponent C Λ j + 1 : ℝ) ^ (bandExponent C Λ j + 1) *
      ((9 * κ j) ^ (bandExponent C Λ j + 1) * d ν j) / η ^ (2 * bandExponent C Λ j + 2) < 1 := by
  have h1 : ∑ ν : Fin m, ∑ j ∈ range Λ, (2 * bandExponent C Λ j + 1 : ℝ) ^
      (bandExponent C Λ j + 1) * ((9 * κ j) ^ (bandExponent C Λ j + 1) * d ν j) /
        η ^ (2 * bandExponent C Λ j + 2) ≤
      ∑ _ν : Fin m, ∑ _j ∈ range Λ, ((2 : ℝ) ^ (Λ + 1))⁻¹ :=
    sum_le_sum fun ν _ => sum_le_sum fun j _ =>
      band_term_le hC hη hη0 (hκ j).1 (hκ j).2 (hd ν j)
  refine h1.trans_lt ?_
  simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ((2 * m * Λ : ℕ) : ℝ) ≤ 2 ^ Λ := by exact_mod_cast hΛ
  push_cast at h2
  have h3 : (0 : ℝ) < 2 ^ Λ := by positivity
  have e : (m : ℝ) * (Λ * ((2 : ℝ) ^ (Λ + 1))⁻¹) = m * Λ / (2 ^ Λ * 2) := by
    rw [pow_succ]
    ring
  rw [e, div_lt_one (by positivity)]
  nlinarith

theorem one_le_comparisonConstant (K : ℝ) : 1 ≤ comparisonConstant K := by
  unfold comparisonConstant
  have : (1 : ℝ) ≤ (9 / 4 : ℝ) ^ ⌈64 * K ^ 6 * Real.log K⌉₊ := one_le_pow₀ (by norm_num)
  nlinarith

theorem posSemidef_supportCount_smul_one_sub {s : Fin v → ℝ} {K : ℝ}
    (hsK : ∀ i, s i ^ 2 ≤ K ^ 2) {x : Matrix (Fin v) (Fin v) ℝ} (hx0 : ∀ i j, 0 ≤ x i j)
    {ω : ℝ} (hωx : ∀ i j, x i j ≤ ω) :
    ((((supportCount x : ℝ) * (ω * (2 * K ^ 2)) : ℝ) : ℂ) •
      (1 : Matrix (Fin v → Fin 2) (Fin v → Fin 2) ℂ) - biasedHamiltonian s x).PosSemidef := by
  have h := posSemidef_sum (univ : Finset (supportPairs x)) fun e _ =>
    posSemidef_relative_term_le hsK hx0 hωx e
  convert h using 1
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_coe, card_supportPairs,
    ← biasedHamiltonian_eq_sum_pairTerm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rfl

theorem re_dotProduct_smul_mulVec {m : Type} [Fintype m] (r : ℝ) (A : Matrix m m ℂ)
    (ψ : m → ℂ) : (star ψ ⬝ᵥ (((r : ℂ) • A) *ᵥ ψ)).re = r * (star ψ ⬝ᵥ (A *ᵥ ψ)).re := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem re_dotProduct_biasedHamiltonian (s : Fin v → ℝ) (w : Matrix (Fin v) (Fin v) ℝ)
    (ψ : (Fin v → Fin 2) → ℂ) :
    (star ψ ⬝ᵥ (biasedHamiltonian s w *ᵥ ψ)).re = bipartiteEnergy s w ψ := by
  rw [dotProduct_mulVec_biasedHamiltonian, Complex.ofReal_re]
  rfl

theorem bipartiteEnergy_le_of_posSemidef {s : Fin v → ℝ} {x y : Matrix (Fin v) (Fin v) ℝ}
    {r : ℝ} (h : (biasedHamiltonian s x - (r : ℂ) • biasedHamiltonian s y).PosSemidef)
    (ψ : (Fin v → Fin 2) → ℂ) : r * bipartiteEnergy s y ψ ≤ bipartiteEnergy s x ψ := by
  have h1 := h.dotProduct_mulVec_nonneg ψ
  rw [sub_mulVec, dotProduct_sub, dotProduct_mulVec_biasedHamiltonian, smul_mulVec,
    dotProduct_smul, dotProduct_mulVec_biasedHamiltonian, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.zero_le_real] at h1
  exact sub_nonneg.1 h1

theorem bipartiteEnergy_le_of_posSemidef' {s : Fin v → ℝ} {x y : Matrix (Fin v) (Fin v) ℝ}
    {r : ℝ} (h : ((r : ℂ) • biasedHamiltonian s y - biasedHamiltonian s x).PosSemidef)
    (ψ : (Fin v → Fin 2) → ℂ) : bipartiteEnergy s x ψ ≤ r * bipartiteEnergy s y ψ := by
  have h1 := h.dotProduct_mulVec_nonneg ψ
  rw [sub_mulVec, dotProduct_sub, dotProduct_mulVec_biasedHamiltonian, smul_mulVec,
    dotProduct_smul, dotProduct_mulVec_biasedHamiltonian, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.zero_le_real] at h1
  exact sub_nonneg.1 h1

theorem posSemidef_leverage_of_graphGap {K : ℝ} (hK : 1 ≤ K) {s : Fin v → ℝ}
    (hs : ∀ i, 1 ≤ s i ∧ s i ≤ K) {w : Matrix (Fin v) (Fin v) ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hd : ∀ i, w i i = 0) {θ : ℝ} (hθ : 0 < θ) (hw : ∀ i j, w i j = 0 ∨ θ ≤ w i j) {γ : ℝ}
    (hγ : 0 < γ) (hgap : HasGraphGap w γ) {i j : Fin v} (hij : i ≠ j) :
    (((2 * comparisonConstant K / (γ * θ) : ℝ) : ℂ) • biasedHamiltonian s w -
      biasedPairOperator s i j).PosSemidef := by
  have hC := one_le_comparisonConstant K
  refine posSemidef_sub_of_re_le (posSemidef_biasedPairOperator s i j).1
    ((posSemidef_biasedHamiltonian s hw0).smul
      (Complex.zero_le_real.2 (by positivity : (0 : ℝ) ≤ 2 * comparisonConstant K / (γ * θ)))).1
    fun ψ => ?_
  rw [re_dotProduct_smul_mulVec, re_dotProduct_biasedHamiltonian,
    dotProduct_mulVec_biasedPairOperator s hij, Complex.ofReal_re]
  exact biasedEnergy_le_of_graphGap hK hs hw0 hd hθ hw hγ hgap hij ψ

theorem eigenvalueCount_biasedHamiltonian_le {K : ℝ} (hK : 1 ≤ K) {L : Finset (Fin v)}
    (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) {α β : ℝ} (hα : 1 ≤ α ∧ α ≤ K)
    (hβ : 1 ≤ β ∧ β ≤ K) {w : Matrix (Fin v) (Fin v) ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hwL : ∀ i j, w i j ≠ 0 → i ∈ L ∧ j ∉ L) {θ : ℝ} (hθ : 0 < θ)
    (hw : ∀ i j, w i j = 0 ∨ θ ≤ w i j) {γ : ℝ} (hγ : 0 < γ) (hgap : HasGraphGap w γ)
    {Λ : ℕ} (hv : v + 1 ≤ 2 ^ Λ) (j : ℕ) :
    (eigenvalueCount (posSemidef_biasedHamiltonian (sideField L α β) hw0).1
      (2 ^ (j + 2) * (γ * θ)) : ℝ) ≤
      2 ^ (2 * Λ * (⌊2 ^ (j + 3) * comparisonConstant K⌋₊ + 1)) := by
  have hC := one_le_comparisonConstant K
  have hc : 0 < γ * θ / comparisonConstant K := by positivity
  have hN := posSemidef_numberOperator L
  have hsub : (biasedHamiltonian (sideField L α β) w -
      ((γ * θ / comparisonConstant K : ℝ) : ℂ) • numberOperator L).PosSemidef := by
    refine posSemidef_sub_of_re_le (hN.smul (Complex.zero_le_real.2 hc.le)).1
      (posSemidef_biasedHamiltonian _ hw0).1 fun ψ => ?_
    rw [re_dotProduct_smul_mulVec, re_dotProduct_biasedHamiltonian]
    exact numberOperator_le_biasedHamiltonian hK hL hLc hα hβ hw0 hwL hθ hw hγ hgap ψ
  have h1 := eigenvalueCount_le_of_posSemidef_sub
    (posSemidef_biasedHamiltonian (sideField L α β) hw0).1 hN.1 hc hsub (2 ^ (j + 2) * (γ * θ))
  have e : 2 ^ (j + 2) * (γ * θ) / (γ * θ / comparisonConstant K) =
      2 ^ (j + 2) * comparisonConstant K := by
    field_simp
  rw [e] at h1
  have h2 := eigenvalueCount_numberOperator_le (x := 2 ^ (j + 2) * comparisonConstant K)
    (by positivity) hL hLc
  have e2 : 2 * (2 ^ (j + 2) * comparisonConstant K) = 2 ^ (j + 3) * comparisonConstant K := by
    ring
  rw [e2] at h2
  set A := ⌊2 ^ (j + 3) * comparisonConstant K⌋₊ + 1
  have hcard : L.card + 1 ≤ 2 ^ Λ := by
    have := card_le_univ L
    rw [Fintype.card_fin] at this
    omega
  have hcard' : Lᶜ.card + 1 ≤ 2 ^ Λ := by
    have := card_le_univ Lᶜ
    rw [Fintype.card_fin] at this
    omega
  have h3 : (L.card + 1) ^ A * (Lᶜ.card + 1) ^ A ≤ 2 ^ (2 * Λ * A) := by
    calc (L.card + 1) ^ A * (Lᶜ.card + 1) ^ A ≤ (2 ^ Λ) ^ A * (2 ^ Λ) ^ A := by gcongr
      _ = 2 ^ (2 * Λ * A) := by rw [← pow_mul, ← pow_add]; ring_nf
  have h4 := (h1.trans h2).trans h3
  exact_mod_cast h4

theorem eq_zero_of_supportCount_eq_zero {x : Matrix (Fin v) (Fin v) ℝ}
    (hx : supportCount x = 0) (hd : ∀ i, x i i = 0) (i j : Fin v) : x i j = 0 := by
  by_cases hij : i = j
  · subst hij
    exact hd i
  · exact (supportCount_eq_zero_iff x).1 hx i j hij

set_option maxHeartbeats 1600000 in
theorem exists_block_sparsifier_of_rounds {m : ℕ} (s : Fin m → Fin v → ℝ) {K : ℝ}
    (hK : 1 ≤ K) (hsK : ∀ ν i, s ν i ^ 2 ≤ K ^ 2) {w : Matrix (Fin v) (Fin v) ℝ}
    (hw0 : ∀ i j, 0 ≤ w i j) (hdiag : ∀ i, w i i = 0) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    {e₀ Λ : ℕ} (he₀ : 1 ≤ e₀) (hΛ1 : 1 ≤ Λ) (hΛ : 2 * m * Λ ≤ 2 ^ Λ)
    (hΛγ : 8 * K ^ 2 * e₀ < 2 ^ Λ * γ)
    (htop : ∀ ν, (((4 * θ * e₀ * K ^ 2 : ℝ) : ℂ) •
      (1 : Matrix (Fin v → Fin 2) (Fin v → Fin 2) ℂ) - biasedHamiltonian (s ν) w).PosSemidef)
    (hlev : ∀ ν i j, i ≠ j → w i j ≠ 0 → (((2 * comparisonConstant K / (γ * θ) : ℝ) : ℂ) •
      biasedHamiltonian (s ν) w - biasedPairOperator (s ν) i j).PosSemidef)
    (hd : ∀ ν (j : ℕ), (eigenvalueCount (posSemidef_biasedHamiltonian (s ν) hw0).1
      (2 ^ (j + 2) * (γ * θ)) : ℝ) ≤
        2 ^ (2 * Λ * (⌊2 ^ (j + 3) * comparisonConstant K⌋₊ + 1)))
    {c : ℝ} (hc : c = (2 * Real.sqrt Λ + 1) * Real.sqrt (288 *
      (2 * Λ * (8 * comparisonConstant K + 1) + Λ + 1) * comparisonConstant K * K ^ 2 * e₀ / γ))
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∀ x : Matrix (Fin v) (Fin v) ℝ, (∀ i j, 0 ≤ x i j) → (∀ i j, w i j = 0 → x i j = 0) →
      supportCount x = k → (∀ i j, x i j ≤ 2 * θ * e₀ / k) → ∀ a : ℝ, 0 ≤ a →
      a + halvingDeviation c N k ≤ 1 / 2 →
      (∀ ν, (biasedHamiltonian (s ν) x -
          ((1 - a : ℝ) : ℂ) • biasedHamiltonian (s ν) w).PosSemidef ∧
        (((1 + 2 * a : ℝ) : ℂ) • biasedHamiltonian (s ν) w -
          biasedHamiltonian (s ν) x).PosSemidef) →
      ∃ x' : Matrix (Fin v) (Fin v) ℝ, (∀ i j, 0 ≤ x' i j) ∧ (∀ i j, x i j = 0 → x' i j = 0) ∧
        supportCount x' ≤ N ∧ ∀ ν,
          (biasedHamiltonian (s ν) x' - ((1 - (a + halvingDeviation c N k) : ℝ) : ℂ) •
            biasedHamiltonian (s ν) w).PosSemidef ∧
          (((1 + 2 * (a + halvingDeviation c N k) : ℝ) : ℂ) • biasedHamiltonian (s ν) w -
            biasedHamiltonian (s ν) x').PosSemidef := by
  set C := comparisonConstant K with hCdef
  have hC : 1 ≤ C := one_le_comparisonConstant K
  set B : ℝ := 2 * Λ * (8 * C + 1) + Λ + 1 with hB
  have hB0 : 0 < B := by positivity
  have he₀R : (1 : ℝ) ≤ e₀ := by exact_mod_cast he₀
  have hrad : 0 < 288 * B * C * K ^ 2 * e₀ / γ := by positivity
  have hc0 : 0 < c := by
    rw [hc]
    exact mul_pos (by positivity) (Real.sqrt_pos.2 hrad)
  have hH0 : ∀ ν, (biasedHamiltonian (s ν) w).PosSemidef := fun ν =>
    posSemidef_biasedHamiltonian (s ν) hw0
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hx0 hxw hk hxω a ha hab hxb
  by_cases hkN : k ≤ N
  · refine ⟨x, hx0, fun _ _ h => h, hk ▸ hkN, fun ν => ?_⟩
    rw [halvingDeviation, ite_eq_left hkN, add_zero]
    exact hxb ν
  · push Not at hkN
    have hkpos : 0 < k := by omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hk0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hkR
    have hhd0 := halvingDeviation_nonneg hc0.le hN k
    have ha2 : a ≤ 1 / 2 := by linarith
    set η := Real.sqrt (288 * B * C * K ^ 2 * e₀ / γ) / Real.sqrt k with hη
    have hη0 : 0 < η := div_pos (Real.sqrt_pos.2 hrad) hk0
    set κs : ℝ := 8 * C * K ^ 2 * e₀ / (γ * k) with hκs
    have hη2 : η ^ 2 = 36 * B * κs := by
      rw [hη, div_pow, Real.sq_sqrt hrad.le, Real.sq_sqrt hkR.le, hκs]
      field_simp
      ring
    set ω : ℝ := 2 * θ * e₀ / k with hω
    have hω0 : 0 ≤ ω := by positivity
    set ℓ : ℝ := 2 * C / (γ * θ) with hℓ
    have hℓ0 : 0 ≤ ℓ := by positivity
    have hκ : ∀ j, 0 ≤ bandRelativeBound ω ℓ K (γ * θ) j ∧
        bandRelativeBound ω ℓ K (γ * θ) j ≤ κs / 2 ^ j := by
      intro j
      refine ⟨bandRelativeBound_nonneg hω0 hℓ0 (by positivity) j, ?_⟩
      unfold bandRelativeBound
      split_ifs with hj
      · subst hj
        have e : 2 * ω * ℓ = 8 * C * e₀ / (γ * k) := by
          rw [hω, hℓ]
          field_simp
          ring
        rw [e, pow_zero, div_one, hκs]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ 8 * C * e₀ := by positivity
        nlinarith
      · have e : ω * (2 * K ^ 2) * (2 ^ j * (γ * θ))⁻¹ = 4 * K ^ 2 * e₀ / (γ * k) / 2 ^ j := by
          rw [hω]
          field_simp
          ring
        rw [e, hκs]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
          (by positivity)
        have : 0 ≤ K ^ 2 * e₀ := by positivity
        nlinarith
    have hsum := band_sum_lt_one hΛ (by linarith : (0 : ℝ) ≤ C) hη2 hη0
      (fun j => bandRelativeBound ω ℓ K (γ * θ) j)
      (fun ν j => (eigenvalueCount (hH0 ν).1 (2 ^ (j + 2) * (γ * θ)) : ℝ)) hκ hd
    have hlow : ∀ ν, (biasedHamiltonian (s ν) x -
        ((1 / 2 : ℝ) : ℂ) • biasedHamiltonian (s ν) w).PosSemidef := by
      intro ν
      have e : biasedHamiltonian (s ν) x - ((1 / 2 : ℝ) : ℂ) • biasedHamiltonian (s ν) w =
          (biasedHamiltonian (s ν) x - ((1 - a : ℝ) : ℂ) • biasedHamiltonian (s ν) w) +
            ((1 / 2 - a : ℝ) : ℂ) • biasedHamiltonian (s ν) w := by
        push_cast
        module
      rw [e]
      exact (hxb ν).1.add ((hH0 ν).smul (Complex.zero_le_real.2 (by linarith)))
    have hlev' : ∀ ν i j, i ≠ j → x i j ≠ 0 →
        ((ℓ : ℂ) • biasedHamiltonian (s ν) w - biasedPairOperator (s ν) i j).PosSemidef :=
      fun ν i j hij hx => hlev ν i j hij fun h => hx (hxw i j h)
    have htop' : ∀ ν k', (posSemidef_biasedHamiltonian (s ν) hx0).1.eigenvalues k' <
        2 ^ Λ * (γ * θ) := by
      intro ν k'
      have e : ((8 * θ * e₀ * K ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin v → Fin 2) (Fin v → Fin 2) ℂ) - biasedHamiltonian (s ν) x =
          ((2 : ℝ) : ℂ) • (((4 * θ * e₀ * K ^ 2 : ℝ) : ℂ) • 1 - biasedHamiltonian (s ν) w) +
            (((1 + 2 * a : ℝ) : ℂ) • biasedHamiltonian (s ν) w - biasedHamiltonian (s ν) x) +
            ((1 - 2 * a : ℝ) : ℂ) • biasedHamiltonian (s ν) w := by
        push_cast
        module
      have hpsd : (((8 * θ * e₀ * K ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin v → Fin 2) (Fin v → Fin 2) ℂ) -
            biasedHamiltonian (s ν) x).PosSemidef := by
        rw [e]
        exact (((htop ν).smul (Complex.zero_le_real.2 (by norm_num))).add (hxb ν).2).add
          ((hH0 ν).smul (Complex.zero_le_real.2 (by linarith)))
      have h1 := eigenvalues_le_of_posSemidef_smul_one_sub
        (posSemidef_biasedHamiltonian (s ν) hx0).1 hpsd k'
      have h2 : 8 * θ * e₀ * K ^ 2 < 2 ^ Λ * (γ * θ) := by nlinarith
      linarith
    obtain ⟨x₁, hx₁0, hx₁z, hx₁2, hcount, hx₁b⟩ := exists_block_round s hsK hx0 hω0 hxω
      (fun ν => biasedHamiltonian (s ν) w) hH0 hlow hℓ0 hlev' (by positivity) hΛ1 htop' hη0
      (bandExponent C Λ) hsum
    have hδ : (2 * Real.sqrt Λ + 1) * η = c / Real.sqrt k := by
      rw [hη, hc]
      ring
    rw [hδ] at hx₁b
    rw [hk] at hcount
    have hlt : supportCount x₁ < k := by omega
    have hstep := halvingDeviation_step hc0.le hN hkN (show 8 * supportCount x₁ ≤ 5 * k by omega)
    have hhd₁ := halvingDeviation_nonneg hc0.le hN (supportCount x₁)
    set δ := c / Real.sqrt k with hδdef
    have hδ0 : 0 ≤ δ := by positivity
    have hx₁ω : ∀ i j, x₁ i j ≤ 2 * θ * e₀ / supportCount x₁ := by
      intro i j
      rcases Nat.eq_zero_or_pos (supportCount x₁) with h0 | h0
      · have hd₁ : ∀ i, x₁ i i = 0 := fun i => hx₁z i i (hxw i i (hdiag i))
        rw [eq_zero_of_supportCount_eq_zero h0 hd₁ i j, h0, Nat.cast_zero, div_zero]
      · have hk₁R : (0 : ℝ) < supportCount x₁ := by exact_mod_cast h0
        have h1 := hx₁2 i j
        have h2 := hxω i j
        have h3 : 4 * θ * e₀ / k ≤ 2 * θ * e₀ / supportCount x₁ := by
          rw [div_le_div_iff₀ hkR hk₁R]
          have : (2 * supportCount x₁ : ℝ) ≤ k := by exact_mod_cast hcount
          have : 0 ≤ θ * e₀ := by positivity
          nlinarith
        have e : 2 * (2 * θ * e₀ / k) = 4 * θ * e₀ / k := by ring
        linarith
    have hb₁ : ∀ ν, (biasedHamiltonian (s ν) x₁ -
        ((1 - (a + δ) : ℝ) : ℂ) • biasedHamiltonian (s ν) w).PosSemidef ∧
        (((1 + 2 * (a + δ) : ℝ) : ℂ) • biasedHamiltonian (s ν) w -
          biasedHamiltonian (s ν) x₁).PosSemidef := by
      intro ν
      constructor
      · have e : biasedHamiltonian (s ν) x₁ - ((1 - (a + δ) : ℝ) : ℂ) • biasedHamiltonian (s ν) w =
            (biasedHamiltonian (s ν) x₁ - ((1 - δ : ℝ) : ℂ) • biasedHamiltonian (s ν) x) +
              ((1 - δ : ℝ) : ℂ) • (biasedHamiltonian (s ν) x -
                ((1 - a : ℝ) : ℂ) • biasedHamiltonian (s ν) w) +
              ((a * δ : ℝ) : ℂ) • biasedHamiltonian (s ν) w := by
          push_cast
          module
        rw [e]
        exact (((hx₁b ν).1.add ((hxb ν).1.smul (Complex.zero_le_real.2 (by linarith)))).add
          ((hH0 ν).smul (Complex.zero_le_real.2 (by positivity))))
      · have e : ((1 + 2 * (a + δ) : ℝ) : ℂ) • biasedHamiltonian (s ν) w -
            biasedHamiltonian (s ν) x₁ =
            (((1 + δ : ℝ) : ℂ) • biasedHamiltonian (s ν) x - biasedHamiltonian (s ν) x₁) +
              ((1 + δ : ℝ) : ℂ) • (((1 + 2 * a : ℝ) : ℂ) • biasedHamiltonian (s ν) w -
                biasedHamiltonian (s ν) x) +
              ((δ * (1 - 2 * a) : ℝ) : ℂ) • biasedHamiltonian (s ν) w := by
          push_cast
          module
        rw [e]
        have : 0 ≤ δ * (1 - 2 * a) := mul_nonneg hδ0 (by linarith)
        exact (((hx₁b ν).2.add ((hxb ν).2.smul (Complex.zero_le_real.2 (by linarith)))).add
          ((hH0 ν).smul (Complex.zero_le_real.2 this)))
    have hab₁ : a + δ + halvingDeviation c N (supportCount x₁) ≤ 1 / 2 := by
      have h1 : δ + halvingDeviation c N (supportCount x₁) ≤ halvingDeviation c N k := hstep
      linarith
    have ha₁ : 0 ≤ a + δ := add_nonneg ha hδ0
    obtain ⟨x', hx'0, hx'z, hx'N, hx'b⟩ := ih _ hlt x₁ hx₁0 (fun i j h => hx₁z i j (hxw i j h))
      rfl hx₁ω (a + δ) ha₁ hab₁ hb₁
    refine ⟨x', hx'0, fun i j h => hx'z i j (hx₁z i j h), hx'N, fun ν => ⟨?_, ?_⟩⟩
    · have e : biasedHamiltonian (s ν) x' - ((1 - (a + halvingDeviation c N k) : ℝ) : ℂ) •
          biasedHamiltonian (s ν) w = (biasedHamiltonian (s ν) x' -
            ((1 - (a + δ + halvingDeviation c N (supportCount x₁)) : ℝ) : ℂ) •
              biasedHamiltonian (s ν) w) + ((halvingDeviation c N k -
                (δ + halvingDeviation c N (supportCount x₁)) : ℝ) : ℂ) •
                  biasedHamiltonian (s ν) w := by
        push_cast
        module
      rw [e]
      exact (hx'b ν).1.add ((hH0 ν).smul (Complex.zero_le_real.2 (by linarith)))
    · have e : ((1 + 2 * (a + halvingDeviation c N k) : ℝ) : ℂ) • biasedHamiltonian (s ν) w -
          biasedHamiltonian (s ν) x' = (((1 + 2 * (a + δ +
            halvingDeviation c N (supportCount x₁)) : ℝ) : ℂ) • biasedHamiltonian (s ν) w -
              biasedHamiltonian (s ν) x') + ((2 * (halvingDeviation c N k -
                (δ + halvingDeviation c N (supportCount x₁))) : ℝ) : ℂ) •
                  biasedHamiltonian (s ν) w := by
        push_cast
        module
      rw [e]
      exact (hx'b ν).2.add ((hH0 ν).smul (Complex.zero_le_real.2 (by linarith)))

set_option maxHeartbeats 800000 in
theorem exists_block_sparsifier {K : ℝ} (hK : 1 ≤ K) {m : ℕ} (α β : Fin m → ℝ)
    (hαβ : ∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) {L : Finset (Fin v)}
    {w : Matrix (Fin v) (Fin v) ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hwL : ∀ i j, w i j ≠ 0 → i ∈ L ∧ j ∉ L) {θ : ℝ} (hθ : 0 < θ)
    (hw : ∀ i j, w i j = 0 ∨ θ ≤ w i j ∧ w i j ≤ 2 * θ) {γ : ℝ} (hγ : 0 < γ)
    (hgap : HasGraphGap w γ) {Λ : ℕ} (hΛ1 : 1 ≤ Λ) (hv : v + 1 ≤ 2 ^ Λ)
    (hΛ : 2 * m * Λ ≤ 2 ^ Λ) (hΛγ : 8 * K ^ 2 * supportCount w < 2 ^ Λ * γ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Matrix (Fin v) (Fin v) ℝ, (∀ i j, 0 ≤ w' i j) ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      (supportCount w' : ℝ) ≤ blockConstant K * Λ ^ 2 * supportCount w / (γ * ε ^ 2) + 1 ∧
      ∀ ν ψ, (1 - ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ ≤
          bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ∧
        bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ≤
          (1 + ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ := by
  have hC := one_le_comparisonConstant K
  have hdiag : ∀ i, w i i = 0 := fun i => by
    by_contra h
    have := hwL i i h
    exact this.2 this.1
  have hbc0 : 0 ≤ blockConstant K := by
    unfold blockConstant
    have : (0 : ℝ) ≤ comparisonConstant K := by linarith
    positivity
  have hE0 : ∀ (s : Fin v → ℝ) ψ, 0 ≤ bipartiteEnergy s w ψ := fun s ψ =>
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw0 i j) (biasedEnergy_nonneg _ _ _ _)
  set s : Fin m → Fin v → ℝ := fun ν => sideField L (α ν) (β ν) with hs
  have hs1 : ∀ ν i, 1 ≤ s ν i ∧ s ν i ≤ K := fun ν i => by
    simp only [hs, sideField]
    split_ifs
    · exact ⟨(hαβ ν).1, (hαβ ν).2.1⟩
    · exact ⟨(hαβ ν).2.2.1, (hαβ ν).2.2.2⟩
  have hsK : ∀ ν i, s ν i ^ 2 ≤ K ^ 2 := fun ν i =>
    pow_le_pow_left₀ (by linarith [(hs1 ν i).1]) (hs1 ν i).2 2
  rcases Nat.eq_zero_or_pos (supportCount w) with he0 | he0
  · refine ⟨w, hw0, fun _ _ h => h, ?_, fun ν ψ => ?_⟩
    · rw [he0, Nat.cast_zero, mul_zero, zero_div, zero_add]
      exact zero_le_one
    · have hE := hE0 (sideField L (α ν) (β ν)) ψ
      constructor <;> nlinarith
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, w i j ≠ 0 := by
    by_contra h
    push Not at h
    have := (supportCount_eq_zero_iff w).2 fun i j _ => h i j
    omega
  have hL : L.Nonempty := ⟨i₀, (hwL i₀ j₀ hij₀).1⟩
  have hLc : Lᶜ.Nonempty := ⟨j₀, mem_compl.2 (hwL i₀ j₀ hij₀).2⟩
  set e₀ := supportCount w with he₀
  have hwθ : ∀ i j, w i j = 0 ∨ θ ≤ w i j := fun i j => (hw i j).imp id And.left
  have hw2 : ∀ i j, w i j ≤ 2 * θ := fun i j => by
    rcases hw i j with h | h
    · rw [h]
      positivity
    · exact h.2
  have htop : ∀ ν, (((4 * θ * e₀ * K ^ 2 : ℝ) : ℂ) •
      (1 : Matrix (Fin v → Fin 2) (Fin v → Fin 2) ℂ) - biasedHamiltonian (s ν) w).PosSemidef := by
    intro ν
    have h := posSemidef_supportCount_smul_one_sub (hsK ν) hw0 hw2
    have e : (e₀ : ℝ) * (2 * θ * (2 * K ^ 2)) = 4 * θ * e₀ * K ^ 2 := by ring
    rwa [e] at h
  have hlev : ∀ ν i j, i ≠ j → w i j ≠ 0 → (((2 * comparisonConstant K / (γ * θ) : ℝ) : ℂ) •
      biasedHamiltonian (s ν) w - biasedPairOperator (s ν) i j).PosSemidef :=
    fun ν i j hij _ => posSemidef_leverage_of_graphGap hK (hs1 ν) hw0 hdiag hθ hwθ hγ hgap hij
  have hd : ∀ ν (j : ℕ), (eigenvalueCount (posSemidef_biasedHamiltonian (s ν) hw0).1
      (2 ^ (j + 2) * (γ * θ)) : ℝ) ≤
        2 ^ (2 * Λ * (⌊2 ^ (j + 3) * comparisonConstant K⌋₊ + 1)) := fun ν j =>
    eigenvalueCount_biasedHamiltonian_le hK hL hLc ⟨(hαβ ν).1, (hαβ ν).2.1⟩
      ⟨(hαβ ν).2.2.1, (hαβ ν).2.2.2⟩ hw0 hwL hθ hwθ hγ hgap hv j
  set C := comparisonConstant K with hCdef
  set B : ℝ := 2 * Λ * (8 * C + 1) + Λ + 1 with hB
  set c := (2 * Real.sqrt Λ + 1) * Real.sqrt (288 * B * C * K ^ 2 * e₀ / γ) with hc
  have he₀R : (1 : ℝ) ≤ e₀ := by exact_mod_cast he0
  have hrad : 0 < 288 * B * C * K ^ 2 * e₀ / γ := by positivity
  have hc0 : 0 < c := mul_pos (by positivity) (Real.sqrt_pos.2 hrad)
  set N := ⌈256 * c ^ 2 / ε ^ 2⌉₊ with hNdef
  have hpos : 0 < 256 * c ^ 2 / ε ^ 2 := by positivity
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.2 hpos
  have hNle : 256 * c ^ 2 / ε ^ 2 ≤ N := Nat.le_ceil _
  have hN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hcε : 16 * c ≤ ε * Real.sqrt N := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow (16 : ℝ) c 2, mul_pow ε (Real.sqrt N) 2, Real.sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hNle
    nlinarith
  have hhdε : halvingDeviation c N e₀ ≤ ε / 2 := by
    refine (halvingDeviation_le hc0.le hN e₀).trans ?_
    rw [div_le_iff₀ hN0]
    linarith
  have hhd0 := halvingDeviation_nonneg hc0.le hN e₀
  have hwb : ∀ i j, w i j ≤ 2 * θ * e₀ / e₀ := fun i j => by
    rw [mul_div_assoc, div_self (by positivity), mul_one]
    exact hw2 i j
  have hb : ∀ ν, (biasedHamiltonian (s ν) w -
      ((1 - 0 : ℝ) : ℂ) • biasedHamiltonian (s ν) w).PosSemidef ∧
      (((1 + 2 * 0 : ℝ) : ℂ) • biasedHamiltonian (s ν) w -
        biasedHamiltonian (s ν) w).PosSemidef := fun ν => by
    rw [sub_zero, mul_zero, add_zero, Complex.ofReal_one, one_smul, sub_self]
    exact ⟨PosSemidef.zero, PosSemidef.zero⟩
  obtain ⟨w', hw'0, hw'z, hw'N, hw'b⟩ := exists_block_sparsifier_of_rounds s hK hsK hw0 hdiag
    hθ hγ he0 hΛ1 hΛ hΛγ htop hlev hd hc hN e₀ w hw0 (fun _ _ h => h) rfl hwb 0 le_rfl
    (by linarith) hb
  refine ⟨w', hw'0, hw'z, ?_, fun ν ψ => ?_⟩
  · have h1 : (supportCount w' : ℝ) ≤ N := by exact_mod_cast hw'N
    have h2 : (N : ℝ) < 256 * c ^ 2 / ε ^ 2 + 1 := Nat.ceil_lt_add_one hpos.le
    have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ1
    have hsq : (2 * Real.sqrt Λ + 1) ^ 2 ≤ 9 * Λ := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ Λ by positivity)
      have h4 : 1 ≤ Real.sqrt Λ := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt hΛR
      nlinarith
    have hBl : B ≤ Λ * (16 * C + 4) := by
      rw [hB]
      nlinarith
    have hc2 : c ^ 2 = (2 * Real.sqrt Λ + 1) ^ 2 * (288 * B * C * K ^ 2 * e₀ / γ) := by
      rw [hc, mul_pow, Real.sq_sqrt hrad.le]
    have h4 : c ^ 2 ≤ (9 * Λ) * (288 * (Λ * (16 * C + 4)) * C * K ^ 2 * e₀ / γ) := by
      rw [hc2]
      have : 0 ≤ C := by linarith
      gcongr
    have h5 : 256 * c ^ 2 / ε ^ 2 ≤ blockConstant K * Λ ^ 2 * e₀ / (γ * ε ^ 2) := by
      calc 256 * c ^ 2 / ε ^ 2 ≤
            256 * ((9 * Λ) * (288 * (Λ * (16 * C + 4)) * C * K ^ 2 * e₀ / γ)) / ε ^ 2 := by
            gcongr
        _ = blockConstant K * Λ ^ 2 * e₀ / (γ * ε ^ 2) := by
            unfold blockConstant
            rw [← hCdef]
            field_simp
            ring
    linarith
  · obtain ⟨h1, h2⟩ := hw'b ν
    have g1 := bipartiteEnergy_le_of_posSemidef h1 ψ
    have g2 := bipartiteEnergy_le_of_posSemidef' h2 ψ
    have hE := hE0 (s ν) ψ
    simp only [zero_add] at g1 g2
    have g3 : (1 - ε) * bipartiteEnergy (s ν) w ψ ≤
        (1 - halvingDeviation c N e₀) * bipartiteEnergy (s ν) w ψ :=
      mul_le_mul_of_nonneg_right (by linarith) hE
    have g4 : (1 + 2 * halvingDeviation c N e₀) * bipartiteEnergy (s ν) w ψ ≤
        (1 + ε) * bipartiteEnergy (s ν) w ψ :=
      mul_le_mul_of_nonneg_right (by linarith) hE
    exact ⟨g3.trans g1, g2.trans g4⟩

end

end B0173
