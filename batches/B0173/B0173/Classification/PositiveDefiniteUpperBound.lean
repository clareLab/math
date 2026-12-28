module

public import B0173.Classification.HalvingStep

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

def halvingDeviation (c : ℝ) (N k : ℕ) : ℝ :=
  if k ≤ N then 0 else 4 * c * (2 / Real.sqrt N - 1 / Real.sqrt k)

theorem halvingDeviation_nonneg {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    0 ≤ halvingDeviation c N k := by
  unfold halvingDeviation
  split_ifs with hk
  · exact le_rfl
  · push Not at hk
    have hN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
    have h1 : 1 / Real.sqrt k ≤ 1 / Real.sqrt N :=
      one_div_le_one_div_of_le hN0 (Real.sqrt_le_sqrt (by exact_mod_cast hk.le))
    have h2 : 0 ≤ 1 / Real.sqrt N := by positivity
    have h3 : 2 / Real.sqrt N = 2 * (1 / Real.sqrt N) := by ring
    rw [h3]
    exact mul_nonneg (by positivity) (by linarith)

theorem halvingDeviation_le {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    halvingDeviation c N k ≤ 8 * c / Real.sqrt N := by
  unfold halvingDeviation
  have hN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  split_ifs with hk
  · positivity
  · have h1 : 0 ≤ 1 / Real.sqrt k := by positivity
    have h2 : 8 * c / Real.sqrt N = 4 * c * (2 / Real.sqrt N) := by ring
    rw [h2]
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc) h1
    nlinarith

theorem halvingDeviation_step {c : ℝ} (hc : 0 ≤ c) {N k k₁ : ℕ} (hN : 1 ≤ N) (hk : N < k)
    (hk₁ : 8 * k₁ ≤ 5 * k) :
    c / Real.sqrt k + halvingDeviation c N k₁ ≤ halvingDeviation c N k := by
  have hN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hk0 : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k))
  have hkk : halvingDeviation c N k = 4 * c * (2 / Real.sqrt N - 1 / Real.sqrt k) := by
    unfold halvingDeviation
    rw [ite_eq_right (by omega)]
  rw [hkk]
  have e1 : c / Real.sqrt k = c * (1 / Real.sqrt k) := by ring
  have e2 : 2 / Real.sqrt N = 2 * (1 / Real.sqrt N) := by ring
  rw [e1, e2]
  have hp : 0 ≤ 1 / Real.sqrt k := by positivity
  have hpa : 1 / Real.sqrt k ≤ 1 / Real.sqrt N :=
    one_div_le_one_div_of_le hN0 (Real.sqrt_le_sqrt (by exact_mod_cast hk.le))
  unfold halvingDeviation
  split_ifs with hk₁N
  · have h1 := mul_le_mul_of_nonneg_left hpa hc
    have h2 := mul_nonneg hc hp
    linarith
  · push Not at hk₁N
    have hk₁0 : 0 < Real.sqrt k₁ := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k₁))
    have hsq : 5 * Real.sqrt k₁ ≤ 4 * Real.sqrt k := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have : (8 * k₁ : ℝ) ≤ 5 * k := by exact_mod_cast hk₁
      nlinarith
    have hdiv : 5 / Real.sqrt k ≤ 4 / Real.sqrt k₁ := by
      rw [div_le_div_iff₀ hk0 hk₁0]
      exact hsq
    have e3 : 5 / Real.sqrt k = 5 * (1 / Real.sqrt k) := by ring
    have e4 : 4 / Real.sqrt k₁ = 4 * (1 / Real.sqrt k₁) := by ring
    rw [e3, e4] at hdiv
    have h1 := mul_le_mul_of_nonneg_left hdiv hc
    rw [e2]
    nlinarith

theorem exists_sparsifier_of_halving {M : TwoQubitMatrix} (hM : M.PosDef) (hn : 1 ≤ n)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ}
    (hc : c = Real.sqrt (16 * n * maxEigenvalue M / minEigenvalue M))
    (hcN : 16 * c ≤ Real.sqrt N) (k : ℕ) :
    ∀ w : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w i j) → supportCount w = k →
      ∃ w' : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w' i j) ∧
        (∀ i j, i ≠ j → w i j = 0 → w' i j = 0) ∧ supportCount w' ≤ N ∧
        (hamiltonian M w' -
          ((1 - halvingDeviation c N k : ℝ) : ℂ) • hamiltonian M w).PosSemidef ∧
        (((1 + 2 * halvingDeviation c N k : ℝ) : ℂ) • hamiltonian M w -
          hamiltonian M w').PosSemidef := by
  have hα : 0 < minEigenvalue M := minEigenvalue_pos hM
  have hβ : 0 < maxEigenvalue M := hα.trans_le (minEigenvalue_le_maxEigenvalue hM.1)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrad : 0 < 16 * n * maxEigenvalue M / minEigenvalue M := by
    have : (0 : ℝ) < 16 * n * maxEigenvalue M := by positivity
    exact div_pos this hα
  have hc0 : 0 < c := by rw [hc]; exact Real.sqrt_pos.2 hrad
  have hN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hhalf : ∀ k, halvingDeviation c N k ≤ 1 / 2 := by
    intro k
    refine (halvingDeviation_le hc0.le hN k).trans ?_
    rw [div_le_iff₀ hN0]
    linarith
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro w hw hk
  by_cases hkN : k ≤ N
  · refine ⟨w, hw, fun _ _ _ h => h, hk ▸ hkN, ?_, ?_⟩
    · rw [halvingDeviation, ite_eq_left hkN, sub_zero, Complex.ofReal_one, one_smul, sub_self]
      exact PosSemidef.zero
    · rw [halvingDeviation, ite_eq_left hkN, mul_zero, add_zero, Complex.ofReal_one, one_smul,
        sub_self]
      exact PosSemidef.zero
  · push Not at hkN
    have hkpos : 0 < k := by omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hk0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hkR
    set η := c / Real.sqrt k with hη
    have hηpos : 0 < η := div_pos hc0 hk0
    have hηm : 16 * n * maxEigenvalue M ≤ η ^ 2 * minEigenvalue M * supportCount w := by
      rw [hk, hη, div_pow, Real.sq_sqrt hkR.le, hc, Real.sq_sqrt hrad.le]
      have e : 16 * (n : ℝ) * maxEigenvalue M / minEigenvalue M / k * minEigenvalue M * k =
          16 * n * maxEigenvalue M := by
        field_simp
      rw [e]
    obtain ⟨w₁, hw₁, hs₁, hc₁, hlo₁, hhi₁⟩ :=
      exists_halving_step hM hn hw (hk ▸ hkpos) hηpos hηm
    rw [hk] at hc₁
    have hlt : supportCount w₁ < k := by omega
    obtain ⟨w₂, hw₂, hs₂, hN₂, hlo₂, hhi₂⟩ := ih _ hlt w₁ hw₁ rfl
    set b₁ := halvingDeviation c N (supportCount w₁) with hb₁
    set b := halvingDeviation c N k with hb
    have hb₁0 : 0 ≤ b₁ := halvingDeviation_nonneg hc0.le hN _
    have hb₁h : b₁ ≤ 1 / 2 := hhalf _
    have hstep : η + b₁ ≤ b := halvingDeviation_step hc0.le hN hkN hc₁
    have hH := posSemidef_hamiltonian hM.posSemidef hw
    refine ⟨w₂, hw₂, fun i j hij h => hs₂ i j hij (hs₁ i j hij h), hN₂, ?_, ?_⟩
    · have hcoef : 0 ≤ (1 - b₁) * (1 - η) - (1 - b) := by nlinarith
      have e : hamiltonian M w₂ - ((1 - b : ℝ) : ℂ) • hamiltonian M w =
          (hamiltonian M w₂ - ((1 - b₁ : ℝ) : ℂ) • hamiltonian M w₁) +
            ((1 - b₁ : ℝ) : ℂ) • (hamiltonian M w₁ - ((1 - η : ℝ) : ℂ) • hamiltonian M w) +
              (((1 - b₁) * (1 - η) - (1 - b) : ℝ) : ℂ) • hamiltonian M w := by
        push_cast
        module
      rw [e]
      exact (hlo₂.add (hlo₁.smul (Complex.zero_le_real.2 (by linarith)))).add
        (hH.smul (Complex.zero_le_real.2 hcoef))
    · have hcoef : 0 ≤ (1 + 2 * b) - (1 + 2 * b₁) * (1 + η) := by nlinarith
      have e : ((1 + 2 * b : ℝ) : ℂ) • hamiltonian M w - hamiltonian M w₂ =
          (((1 + 2 * b₁ : ℝ) : ℂ) • hamiltonian M w₁ - hamiltonian M w₂) +
            ((1 + 2 * b₁ : ℝ) : ℂ) • (((1 + η : ℝ) : ℂ) • hamiltonian M w - hamiltonian M w₁) +
              (((1 + 2 * b) - (1 + 2 * b₁) * (1 + η) : ℝ) : ℂ) • hamiltonian M w := by
        push_cast
        module
      rw [e]
      exact (hhi₂.add (hhi₁.smul (Complex.zero_le_real.2 (by linarith)))).add
        (hH.smul (Complex.zero_le_real.2 hcoef))

theorem sparsificationNumber_le_posDef {M : TwoQubitMatrix} (hM : M.PosDef) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hn : 1 ≤ n) :
    sparsificationNumber M n ε ≤
      ⌈7200 * (maxEigenvalue M / minEigenvalue M) * n / ε ^ 2⌉₊ := by
  have hα : 0 < minEigenvalue M := minEigenvalue_pos hM
  have hβ : 0 < maxEigenvalue M := hα.trans_le (minEigenvalue_le_maxEigenvalue hM.1)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N := ⌈7200 * (maxEigenvalue M / minEigenvalue M) * n / ε ^ 2⌉₊ with hNdef
  have hpos : 0 < 7200 * (maxEigenvalue M / minEigenvalue M) * n / ε ^ 2 := by
    have : 0 < maxEigenvalue M / minEigenvalue M := div_pos hβ hα
    positivity
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.2 hpos
  have hNle : 7200 * (maxEigenvalue M / minEigenvalue M) * n / ε ^ 2 ≤ N := Nat.le_ceil _
  have hN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  set c := Real.sqrt (16 * n * maxEigenvalue M / minEigenvalue M) with hc
  have hrad : 0 ≤ 16 * n * maxEigenvalue M / minEigenvalue M := by
    have : (0 : ℝ) ≤ 16 * n * maxEigenvalue M := by positivity
    exact div_nonneg this hα.le
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcε : 16 * c ≤ ε * Real.sqrt N := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad, Real.sq_sqrt (by positivity)]
    have hε2 : 0 < ε ^ 2 := by positivity
    have h1 : 7200 * (maxEigenvalue M / minEigenvalue M) * n ≤ ε ^ 2 * N := by
      rw [div_le_iff₀ hε2] at hNle
      linarith
    have h2 : 16 * (n : ℝ) * maxEigenvalue M / minEigenvalue M =
        16 * (maxEigenvalue M / minEigenvalue M) * n := by ring
    rw [h2]
    have h3 : 0 ≤ (maxEigenvalue M / minEigenvalue M) * n := by positivity
    nlinarith
  have hcN : 16 * c ≤ Real.sqrt N := by nlinarith
  refine sparsificationNumber_le_of_forall fun w hw => ?_
  obtain ⟨w', hw', hs', hN', hlo, hhi⟩ :=
    exists_sparsifier_of_halving hM hn hN hc hcN (supportCount w) w hw rfl
  set b := halvingDeviation c N (supportCount w)
  have hb0 : 0 ≤ b := halvingDeviation_nonneg hc0 hN _
  have hbε : b ≤ ε / 2 := by
    refine (halvingDeviation_le hc0 hN _).trans ?_
    rw [div_le_iff₀ hN0]
    linarith
  have hH := posSemidef_hamiltonian hM.posSemidef hw
  have hsp : IsSparsifier M ε w w' := by
    refine ⟨hw', hs', ?_, ?_⟩
    · have e : hamiltonian M w' - ((1 - ε : ℝ) : ℂ) • hamiltonian M w =
          (hamiltonian M w' - ((1 - b : ℝ) : ℂ) • hamiltonian M w) +
            ((ε - b : ℝ) : ℂ) • hamiltonian M w := by
        push_cast
        module
      rw [e]
      exact hlo.add (hH.smul (Complex.zero_le_real.2 (by linarith)))
    · have e : ((1 + ε : ℝ) : ℂ) • hamiltonian M w - hamiltonian M w' =
          (((1 + 2 * b : ℝ) : ℂ) • hamiltonian M w - hamiltonian M w') +
            ((ε - 2 * b : ℝ) : ℂ) • hamiltonian M w := by
        push_cast
        module
      rw [e]
      exact hhi.add (hH.smul (Complex.zero_le_real.2 (by linarith)))
  refine (Nat.sInf_le ?_).trans hN'
  exact ⟨w', hsp, rfl⟩

end

end B0173
