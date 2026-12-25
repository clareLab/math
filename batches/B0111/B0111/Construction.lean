module

public import B0111.CentralValue
public import B0111.SquareProduct
public import B0111.LFunction
public import B0111.PairSequence
public import B0111.Decay

@[expose] public section

noncomputable section

namespace B0111

open Complex Finset Filter Topology
open scoped ComplexConjugate

theorem natCast_pow_cpow {q : ℕ} (hq : 0 < q) (d : ℕ) (s : ℂ) :
    ((q ^ d : ℕ) : ℂ) ^ s = ((q : ℂ) ^ s) ^ d := by
  have h1 : ((q ^ d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hq d).ne'
  have h2 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [cpow_def_of_ne_zero h1, cpow_def_of_ne_zero h2, ← Complex.exp_nat_mul]
  congr 1
  have e : log ((q ^ d : ℕ) : ℂ) = d * log (q : ℂ) := by
    rw [← ofReal_natCast, ← ofReal_natCast q, ← ofReal_log (Nat.cast_nonneg _),
      ← ofReal_log (Nat.cast_nonneg _), Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [e]
  ring

theorem inverseRootPowerSum_eq {q : ℕ} (n : ℕ) :
    inverseRootPowerSum q n = ((((q : ℝ) ^ (1 / 4 : ℝ)) ^ 3 : ℝ) : ℂ) ^ n +
      (((q : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ^ n := by
  rw [inverseRootPowerSum, rpow_three_quarters (Nat.cast_nonneg q)]
  push_cast
  rfl

theorem setOf_pow_le_eq {ι : Type*} [DecidableEq ι] {deg : ι → ℕ}
    {places : ℕ → Finset ι}
    (hmem : ∀ v d, v ∈ places d ↔ deg v = d) {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : (q : ℝ) ≤ x) :
    {v | (q : ℝ) ^ deg v ≤ x} = ↑(placesUpTo places ⌊Real.log x / Real.log q⌋₊) := by
  ext v
  rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_placesUpTo hmem, pow_le_iff_le_floor_log_div hq hx]

theorem deep_riemann_hypothesis_fails_of_sum_powerSum {ι : Type*} [DecidableEq ι] {deg : ι → ℕ}
    {places : ℕ → Finset ι} (hmem : ∀ v d, v ∈ places d ↔ deg v = d) (hpos : ∀ v, 0 < deg v)
    {q : ℕ} (hq : 2 ≤ q) (hcard : ∀ d, ((places d).card : ℝ) ≤ 2 * (q : ℝ) ^ d)
    {pair : ι → ℂ × ℂ} (h1 : ∀ v, ‖(pair v).1‖ = 1) (h2 : ∀ v, ‖(pair v).2‖ = 1)
    (hc : ∀ n, 0 < n → ∑ d ∈ n.divisors, ∑ v ∈ places d, (d : ℂ) * powerSum (pair v) (n / d) =
      -inverseRootPowerSum q n) :
    ∃ (M : ι → Matrix (Fin 4) (Fin 4) ℂ) (L : ℂ → ℂ),
      (∀ v, M v ∈ Matrix.unitaryGroup (Fin 4) ℂ) ∧
      (∀ s, L s = (1 - (q : ℂ) ^ (3 / 4 - s)) * (1 - (q : ℂ) ^ (1 / 4 - s))) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => localFactor (M v) (q ^ deg v) s) (L s)) ∧
      Differentiable ℂ L ∧
      (∀ s, (q : ℂ) ^ s * L s = (q : ℂ) ^ (1 - s) * L (1 - s)) ∧
      (∀ s, L (conj s) = conj (L s)) ∧
      (∀ s, L s = 0 ↔ ∃ k : ℤ, s = 3 / 4 + 2 * Real.pi * Complex.I * k / Real.log q ∨
        s = 1 / 4 + 2 * Real.pi * Complex.I * k / Real.log q) ∧
      (∃ L₂ : ℂ → ℂ, DifferentiableOn ℂ L₂ {s | 1 / 2 < s.re} ∧ ∀ s : ℂ, 1 / 2 < s.re →
        HasProd (fun v => localFactor (M v ^ 2) (q ^ deg v) s) (L₂ s) ∧ L₂ s ≠ 0) ∧
      (∀ x : ℝ, (q : ℝ) ≤ x →
        ‖partialEulerProduct q deg M (1 / 2) x‖ ≤
          Real.exp (61 - (q : ℝ) ^ ((⌊Real.log x / Real.log q⌋₊ : ℝ) / 4) /
            ⌊Real.log x / Real.log q⌋₊)) ∧
      ∀ r : ℂ, Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ r *
          partialEulerProduct q deg M (1 / 2) x) atTop (𝓝 0) ∧
        ∀ C : ℂ, C ≠ 0 → ¬ Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ r *
          partialEulerProduct q deg M (1 / 2) x) atTop (𝓝 C) := by
  have hq0 : 0 < q := by omega
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 1 < q := by omega
  set b : ℝ := (q : ℝ) ^ (1 / 4 : ℝ) with hb
  have hb0 : 0 < b := by positivity
  have hb4 : b ^ 4 = q := rpow_quarter_pow_four (Nat.cast_nonneg q)
  have hb1 : 1 ≤ b := by
    by_contra h
    replace h := lt_of_not_ge h
    have : b ^ 4 < 1 := pow_lt_one₀ hb0.le h (by norm_num)
    linarith
  have hc' : ∀ n, 0 < n → ∑ d ∈ n.divisors, ∑ v ∈ places d, (d : ℂ) * powerSum (pair v) (n / d) =
      -((((b ^ 3 : ℝ) : ℂ)) ^ n + ((b : ℝ) : ℂ) ^ n) := fun n hn => by
    rw [hc n hn, inverseRootPowerSum_eq]
  set M : ι → Matrix (Fin 4) (Fin 4) ℂ := fun v => Matrix.diagonal (eigenvaluesOfPair (pair v))
    with hM
  have hloc : ∀ v (s : ℂ), localFactor (M v) (q ^ deg v) s =
      (∏ j, (1 - ((q : ℂ) ^ (-s)) ^ deg v * eigenvaluesOfPair (pair v) j))⁻¹ := fun v s => by
    simp only [hM]
    rw [localFactor_diagonal, natCast_pow_cpow hq0]
  have hcentral : ∀ x : ℝ, (q : ℝ) ≤ x →
      ‖partialEulerProduct q deg M (1 / 2) x‖ ≤
        Real.exp (61 - (q : ℝ) ^ ((⌊Real.log x / Real.log q⌋₊ : ℝ) / 4) /
          ⌊Real.log x / Real.log q⌋₊) := by
    intro x hx
    set N := ⌊Real.log x / Real.log q⌋₊ with hN
    rw [partialEulerProduct, setOf_pow_le_eq hmem hq hx, ← hN, finprod_mem_coe_finset]
    have hu : (q : ℂ) ^ (-(1 / 2 : ℂ)) = (((b ^ 2)⁻¹ : ℝ) : ℂ) := by
      have : (b ^ 2)⁻¹ = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q), Real.rpow_neg
          (Nat.cast_nonneg q)]
        norm_num
      rw [this, ofReal_cpow (Nat.cast_nonneg q), ofReal_natCast]
      simp
    have hbN : (q : ℝ) ^ ((N : ℝ) / 4) = b ^ N := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
      ring_nf
    rw [prod_congr rfl fun v _ => hloc v (1 / 2), hu, hbN]
    exact norm_prod_central_le hmem hpos h1 h2 hq hcard hb0 hb4 hc'
  refine ⟨M, fun s => (1 - (q : ℂ) ^ (3 / 4 - s)) * (1 - (q : ℂ) ^ (1 / 4 - s)),
    fun v => diagonal_mem_unitaryGroup (norm_eigenvaluesOfPair (h1 v) (h2 v)), fun s => rfl,
    ?_, lFunction_differentiable hq0, lFunction_functional_equation hq0, lFunction_conj,
    lFunction_eq_zero_iff hq1, ?_, hcentral, fun r => ?_⟩
  · intro s hs
    set u := (q : ℂ) ^ (-s) with hu
    have hnu : ‖u‖ < 1 / q := by
      rw [hu, norm_natCast_cpow_of_pos hq0, neg_re, one_div, ← Real.rpow_neg_one]
      exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hq1) (by linarith)
    have hα : ‖(((b ^ 3 : ℝ)) : ℂ)‖ ≤ q := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hb4]
      nlinarith [pow_le_pow_right₀ hb1 (by norm_num : 3 ≤ 4)]
    have hβ : ‖((b : ℝ) : ℂ)‖ ≤ q := by
      rw [Complex.norm_real, Real.norm_of_nonneg hb0.le, ← hb4]
      nlinarith [pow_le_pow_right₀ hb1 (by norm_num : 1 ≤ 4)]
    have hP := hasProd_localFactors hmem hpos h1 h2 hc' hq hcard hα hβ hnu
    simp only [hloc]
    convert hP using 1
    have e3 : (q : ℂ) ^ (3 / 4 - s) = ((b ^ 3 : ℝ) : ℂ) * u := by
      have h := natCast_cpow_sub hq0 (3 / 4) s
      rw [rpow_three_quarters (Nat.cast_nonneg q), ← hb] at h
      rw [hu, ← h]
      simp
    have e1 : (q : ℂ) ^ (1 / 4 - s) = ((b : ℝ) : ℂ) * u := by
      have h := natCast_cpow_sub hq0 (1 / 4) s
      rw [← hb] at h
      rw [hu, ← h]
      simp
    rw [e3, e1]
  · obtain ⟨L₂, hd, hL⟩ := exists_square_product hmem hpos h1 h2 hq hcard
    refine ⟨L₂, hd, fun s hs => ?_⟩
    obtain ⟨hP, hne⟩ := hL s hs
    refine ⟨?_, hne⟩
    convert hP using 1
    funext v
    simp only [hM, Matrix.diagonal_pow, localFactor_diagonal, Pi.pow_apply]
  · have h0 := tendsto_log_cpow_mul_of_bound hq hcentral r
    refine ⟨h0, fun C hC hC' => hC ?_⟩
    exact (tendsto_nhds_unique h0 hC').symm

end B0111
