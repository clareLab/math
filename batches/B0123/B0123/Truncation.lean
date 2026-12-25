module

public import B0123.BoundaryConvolution
public import SelbergOrthogonality.ShortPrimes.MeanValue
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology Set MeasureTheory B0072

variable {a b : ArithmeticFunction ℂ}

def criticalLineCoeff (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b) (R : ℝ)
    (i : Nat.Primes × ℕ) : ℂ :=
  (Ea.coeff i.1 (i.2 + 1) - Eb.coeff i.1 (i.2 + 1)) * ((i.1 : ℂ) ^ (-(1 / 2 : ℂ))) ^ (i.2 + 1) *
    jacksonTransform (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 / R)

def criticalLineFrequency (i : Nat.Primes × ℕ) : ℝ := -(((i.2 + 1 : ℕ) : ℝ) * Real.log i.1)

def truncatedPrimePowers (R : ℝ) (N : ℕ) : Finset (Nat.Primes × ℕ) :=
  (primePowerFinset R).filter fun i => i.2 = 0 ∨ (i.1 : ℕ) ^ (i.2 + 1) ≤ N

def primePowerBox (N : ℕ) : Finset (Nat.Primes × ℕ) :=
  (Finset.range (N + 1)).subtype Nat.Prime ×ˢ Finset.range (N + 1)

theorem mem_primePowerBox {N : ℕ} {i : Nat.Primes × ℕ} :
    i ∈ primePowerBox N ↔ (i.1 : ℕ) < N + 1 ∧ i.2 < N + 1 := by
  constructor
  · intro h
    have h' := Finset.mem_product.mp h
    exact ⟨Finset.mem_range.mp (Finset.mem_subtype.mp h'.1), Finset.mem_range.mp h'.2⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_subtype.mpr (Finset.mem_range.mpr h1),
      Finset.mem_range.mpr h2⟩

theorem logTerm_mul_eq (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b) (R t : ℝ)
    (i : Nat.Primes × ℕ) :
    Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) ((1 / 2 : ℝ) + t * I) i *
        jacksonTransform (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 / R) =
      criticalLineCoeff Ea Eb R i * cexp (↑(criticalLineFrequency i * t) * I) := by
  have h := prime_cpow_neg_sub_mul_I i.1.2 (1 / 2 : ℂ) (-t) (i.2 + 1)
  have hs : ((1 / 2 : ℝ) : ℂ) + t * I = (1 / 2 : ℂ) - ((-t : ℝ) : ℂ) * I := by
    push_cast
    ring
  simp only [Selberg.logTerm, criticalLineCoeff]
  rw [hs, h, show -t * (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1) = criticalLineFrequency i * t by
    simp only [criticalLineFrequency]; ring]
  ring

theorem norm_jacksonTransform_le_one (ξ : ℝ) : ‖jacksonTransform ξ‖ ≤ 1 :=
  norm_jacksonTransform_le ξ integral_jacksonKernel

theorem rpow_neg_half_sq {p : ℝ} (hp : 0 < p) : (p ^ (-(1 / 2 : ℝ))) ^ 2 = p⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  norm_num
  rw [Real.rpow_neg_one]

theorem norm_criticalLineCoeff_le (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b)
    (R : ℝ) (i : Nat.Primes × ℕ) :
    ‖criticalLineCoeff Ea Eb R i‖ ≤ (‖Ea.coeff i.1 (i.2 + 1)‖ + ‖Eb.coeff i.1 (i.2 + 1)‖) *
      ((i.1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (i.2 + 1) := by
  rw [criticalLineCoeff, norm_mul, norm_mul, norm_pow, Selberg.prime_power_norm i.1.2]
  have h1 := norm_jacksonTransform_le_one (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 / R)
  have h2 := norm_sub_le (Ea.coeff i.1 (i.2 + 1)) (Eb.coeff i.1 (i.2 + 1))
  have e : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  simp only [e]
  calc ‖Ea.coeff i.1 (i.2 + 1) - Eb.coeff i.1 (i.2 + 1)‖ * ((i.1 : ℝ) ^ (-(1 / 2 : ℝ))) ^
        (i.2 + 1) * ‖jacksonTransform (((i.2 + 1 : ℕ) : ℝ) * Real.log i.1 / R)‖
      ≤ (‖Ea.coeff i.1 (i.2 + 1)‖ + ‖Eb.coeff i.1 (i.2 + 1)‖) *
          ((i.1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (i.2 + 1) * 1 := by gcongr
    _ = _ := mul_one _

theorem sum_eq_sum_Icc {β : Type*} [AddCommMonoid β] {M : ℕ} {S : Finset (Nat.Primes × ℕ)}
    (hS1 : ∀ i ∈ S, i.2 = 1) (hSM : ∀ i ∈ S, (i.1 : ℕ) ≤ M) (F : Nat.Primes × ℕ → β) :
    ∑ i ∈ S, F i = ∑ n ∈ Finset.Icc 1 M,
      if hn : n.Prime then (if (⟨n, hn⟩, 1) ∈ S then F (⟨n, hn⟩, 1) else 0) else 0 := by
  set f : ℕ → β := fun n =>
    if hn : n.Prime then (if (⟨n, hn⟩, 1) ∈ S then F (⟨n, hn⟩, 1) else 0) else 0 with hf
  have heq : ∀ i ∈ S, (⟨(i.1 : ℕ), i.1.2⟩, 1) = i := fun i hi => by
    rw [← hS1 i hi]
    rfl
  have hinj : Set.InjOn (fun i : Nat.Primes × ℕ => (i.1 : ℕ)) S := fun i hi j hj e => by
    rw [← heq i hi, ← heq j hj]
    simp only at e
    simp [e]
  have hsub : S.image (fun i : Nat.Primes × ℕ => (i.1 : ℕ)) ⊆ Finset.Icc 1 M := fun n hn => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨i.1.2.one_lt.le, hSM i hi⟩
  rw [← Finset.sum_subset hsub fun n _ hn => ?_, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [dite_eq_left i.1.2, heq i hi, ite_eq_left hi]
  · split_ifs with h1 h2
    · exact absurd (Finset.mem_image.mpr ⟨_, h2, rfl⟩) hn
    · rfl
    · rfl

theorem tendsto_tsum_tail {f : Nat.Primes × ℕ → ℝ} (hf : Summable f) (hf0 : ∀ i, 0 ≤ f i) :
    Tendsto (fun N : ℕ => ∑' i, if N < (i.1 : ℕ) ^ (i.2 + 1) then f i else 0) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℕ))
    (f := fun N i => if N < (i.1 : ℕ) ^ (i.2 + 1) then f i else 0) (g := fun _ => (0 : ℝ))
    (bound := f) hf (fun i => tendsto_const_nhds.congr' ?_) (Eventually.of_forall fun N i => ?_)
  · simpa using h
  · filter_upwards [eventually_ge_atTop ((i.1 : ℕ) ^ (i.2 + 1))] with N hN
    rw [ite_eq_right (not_lt.mpr hN)]
  · split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (hf0 i)]
    · rw [norm_zero]
      exact hf0 i

theorem sum_le_tsum_tail {f : Nat.Primes × ℕ → ℝ} (hf : Summable f) (hf0 : ∀ i, 0 ≤ f i)
    (N : ℕ) (S : Finset (Nat.Primes × ℕ)) (hS : ∀ i ∈ S, N < (i.1 : ℕ) ^ (i.2 + 1)) :
    ∑ i ∈ S, f i ≤ ∑' i, if N < (i.1 : ℕ) ^ (i.2 + 1) then f i else 0 := by
  have hs : Summable fun i => if N < (i.1 : ℕ) ^ (i.2 + 1) then f i else 0 :=
    hf.of_nonneg_of_le (fun i => by split_ifs <;> simp [hf0 i]) fun i => by
      split_ifs <;> simp [hf0 i]
  calc ∑ i ∈ S, f i = ∑ i ∈ S, if N < (i.1 : ℕ) ^ (i.2 + 1) then f i else 0 :=
        Finset.sum_congr rfl fun i hi => (ite_eq_left (hS i hi)).symm
    _ ≤ _ := hs.sum_le_tsum S fun i _ => by split_ifs <;> simp [hf0 i]

def squareCoeffBound (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b) (θ : ℝ)
    (i : Nat.Primes × ℕ) : ℝ :=
  if i.2 = 1 then (‖Ea.coeff i.1 2‖ + ‖Eb.coeff i.1 2‖) ^ 2 * (i.1 : ℝ) ^ (-(1 + θ)) else 0

theorem squareCoeffBound_nonneg (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b)
    (θ : ℝ) (i : Nat.Primes × ℕ) : 0 ≤ squareCoeffBound Ea Eb θ i := by
  unfold squareCoeffBound
  split_ifs <;> positivity

theorem summable_squareCoeffBound (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b)
    (hra : RamanujanBound a) (hrb : RamanujanBound b) (ha : a 1 = 1) (hb : b 1 = 1) {θ : ℝ}
    (hθ : 0 < θ) : Summable (squareCoeffBound Ea Eb θ) := by
  obtain ⟨Ba, hBa, hA⟩ := Ea.norm_coeff_le_pow hra ha (ε := θ / 8) (by positivity)
  obtain ⟨Bb, hBb, hB⟩ := Eb.norm_coeff_le_pow hrb hb (ε := θ / 8) (by positivity)
  set K := (Ba ^ 2 + Bb ^ 2) ^ 2 with hK
  have hprim : Summable fun p : Nat.Primes => K * (p : ℝ) ^ (-(1 + θ / 2)) :=
    (summable_primes_rpow (by linarith)).mul_left K
  have hind : Summable fun j : ℕ => if j = 1 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {1}) fun j hj => by
      simp only [Finset.mem_singleton] at hj
      simp [hj]
  have hprod := hprim.mul_of_nonneg hind (fun p => by positivity) fun j => by
    split_ifs <;> norm_num
  refine hprod.of_nonneg_of_le (squareCoeffBound_nonneg Ea Eb θ) fun i => ?_
  unfold squareCoeffBound
  split_ifs with h
  · have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.1.2.pos
    have h1 := hA i.1 i.1.2 2 (by norm_num)
    have h2 := hB i.1 i.1.2 2 (by norm_num)
    have hq : (i.1 : ℝ) ^ ((2 : ℕ) * (θ / 8)) = (i.1 : ℝ) ^ (θ / 4) := by
      congr 1
      push_cast
      ring
    rw [hq] at h1 h2
    have hsum : ‖Ea.coeff i.1 2‖ + ‖Eb.coeff i.1 2‖ ≤ (Ba ^ 2 + Bb ^ 2) * (i.1 : ℝ) ^ (θ / 4) := by
      linarith
    have hsq : (‖Ea.coeff i.1 2‖ + ‖Eb.coeff i.1 2‖) ^ 2 ≤ K * (i.1 : ℝ) ^ (θ / 2) := by
      calc _ ≤ ((Ba ^ 2 + Bb ^ 2) * (i.1 : ℝ) ^ (θ / 4)) ^ 2 := by gcongr
        _ = K * ((i.1 : ℝ) ^ (θ / 4)) ^ 2 := by rw [hK]; ring
        _ = K * (i.1 : ℝ) ^ (θ / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
          congr 2
          push_cast
          ring
    calc (‖Ea.coeff i.1 2‖ + ‖Eb.coeff i.1 2‖) ^ 2 * (i.1 : ℝ) ^ (-(1 + θ))
        ≤ K * (i.1 : ℝ) ^ (θ / 2) * (i.1 : ℝ) ^ (-(1 + θ)) := by gcongr
      _ = K * (i.1 : ℝ) ^ (-(1 + θ / 2)) * 1 := by
          rw [mul_assoc, ← Real.rpow_add hp, mul_one]
          congr 2
          ring
  · positivity

theorem rpow_neg_half_eq {p : ℝ} (hp : 0 < p) : p ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt p := by
  rw [Real.rpow_neg hp.le, Real.sqrt_eq_rpow, one_div, one_div]

theorem sum_norm_head_le (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b) (R : ℝ)
    (N : ℕ) : ∑ i ∈ truncatedPrimePowers R N, ‖criticalLineCoeff Ea Eb R i‖ ≤
      primeDiscrepancy a b (Real.exp R) + ∑ i ∈ primePowerBox N,
        (‖Ea.coeff i.1 (i.2 + 1)‖ + ‖Eb.coeff i.1 (i.2 + 1)‖) *
          ((i.1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (i.2 + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (truncatedPrimePowers R N) fun i => i.2 = 0]
  refine add_le_add ?_ ?_
  · set H1 := (truncatedPrimePowers R N).filter fun i => i.2 = 0 with hH1
    have hmem : ∀ i ∈ H1, i.2 = 0 ∧ (i.1 : ℕ) ≤ ⌊Real.exp R⌋₊ := fun i hi => by
      rw [hH1, Finset.mem_filter, truncatedPrimePowers, Finset.mem_filter] at hi
      refine ⟨hi.2, ?_⟩
      have := (mem_primePowerFinset.mp hi.1.1).1
      omega
    set f : ℕ → ℝ := fun n => ‖a n - b n‖ / Real.sqrt n with hf
    have hle : ∀ i ∈ H1, ‖criticalLineCoeff Ea Eb R i‖ ≤ f (i.1 : ℕ) := by
      intro i hi
      have h0 := (hmem i hi).1
      have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.1.2.pos
      rw [criticalLineCoeff, h0, zero_add, Ea.coeff_one _ i.1.2, Eb.coeff_one _ i.1.2, pow_one,
        norm_mul, norm_mul, Selberg.prime_power_norm i.1.2]
      have h1 := norm_jacksonTransform_le_one ((((0 : ℕ) + 1 : ℕ) : ℝ) * Real.log i.1 / R)
      have e0 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      have e : (i.1 : ℝ) ^ (-(1 / 2 : ℂ).re) = 1 / Real.sqrt i.1 := by
        simp only [e0]
        exact rpow_neg_half_eq hp
      simp only [e]
      rw [hf]
      calc ‖a i.1 - b i.1‖ * (1 / Real.sqrt i.1) *
            ‖jacksonTransform ((((0 : ℕ) + 1 : ℕ) : ℝ) * Real.log i.1 / R)‖
          ≤ ‖a i.1 - b i.1‖ * (1 / Real.sqrt i.1) * 1 := by gcongr
        _ = ‖a (i.1 : ℕ) - b (i.1 : ℕ)‖ / Real.sqrt ((i.1 : ℕ) : ℝ) := by ring
    have hinj : Set.InjOn (fun i : Nat.Primes × ℕ => (i.1 : ℕ)) H1 := fun i hi j hj e => by
      have h1 := (hmem i hi).1
      have h2 := (hmem j hj).1
      exact Prod.ext (Subtype.ext e) (h1.trans h2.symm)
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.sum_image (f := f) hinj, primeDiscrepancy]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => by positivity
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨(hmem i hi).2, i.1.2⟩
  · refine (Finset.sum_le_sum fun i _ => norm_criticalLineCoeff_le Ea Eb R i).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => by positivity
    rw [Finset.mem_filter, truncatedPrimePowers, Finset.mem_filter] at hi
    obtain ⟨⟨-, h1⟩, h2⟩ := hi
    have hN : (i.1 : ℕ) ^ (i.2 + 1) ≤ N := h1.resolve_left h2
    have hp2 : 2 ≤ (i.1 : ℕ) := i.1.2.two_le
    have hpN : (i.1 : ℕ) ≤ N :=
      le_trans (Nat.le_self_pow (by omega) _) hN
    have hkN : i.2 ≤ N := by
      have h3 : 2 ^ (i.2 + 1) ≤ (i.1 : ℕ) ^ (i.2 + 1) := Nat.pow_le_pow_left hp2 _
      have h4 : i.2 + 1 < 2 ^ (i.2 + 1) := Nat.lt_two_pow_self
      omega
    exact mem_primePowerBox.mpr ⟨by omega, by omega⟩

theorem exists_integral_norm_sq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (S : Finset (Nat.Primes × ℕ)) (F : Nat.Primes × ℕ → ℂ) (T : ℝ),
      (∀ i ∈ S, i.2 = 1) → (∀ i ∈ S, (i.1 : ℕ) ≤ M) → 0 ≤ T →
      ∫ t in T..2 * T, ‖∑ i ∈ S, F i * cexp (↑(criticalLineFrequency i * t) * I)‖ ^ 2 ≤
        T * ∑ i ∈ S, ‖F i‖ ^ 2 + C * ∑ i ∈ S, ‖F i‖ ^ 2 * (i.1 : ℕ) := by
  obtain ⟨C, hC⟩ := Selberg.ShortPrimes.mean_value_theorem
  refine ⟨|C| / 2, by positivity, fun M S F T hS1 hSM hT => ?_⟩
  set β : ℕ → ℂ := fun n =>
    if hn : n.Prime then (if (⟨n, hn⟩, 1) ∈ S then F (⟨n, hn⟩, 1) else 0) else 0 with hβ
  set Φ : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 M, β n * (n : ℂ) ^ (-(t : ℂ) * I) with hΦ
  have hpt : ∀ t : ℝ, ∑ i ∈ S, F i * cexp (↑(criticalLineFrequency i * t) * I) = Φ (2 * t) := by
    intro t
    rw [sum_eq_sum_Icc hS1 hSM]
    simp only [hΦ]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [Selberg.ShortPrimes.natCast_cpow_neg_mul_I hn0]
    simp only [hβ]
    split_ifs with h1 h2
    · have e : criticalLineFrequency (⟨n, h1⟩, 1) * t = -((2 * t) * Real.log n) := by
        simp only [criticalLineFrequency]
        push_cast
        ring
      rw [e]
    · simp
    · simp
  have hsq : ∀ (G : Nat.Primes × ℕ → ℝ), ∑ i ∈ S, G i = ∑ n ∈ Finset.Icc 1 M,
      if hn : n.Prime then (if (⟨n, hn⟩, 1) ∈ S then G (⟨n, hn⟩, 1) else 0) else 0 :=
    fun G => sum_eq_sum_Icc hS1 hSM G
  have h1 : ∑ n ∈ Finset.Icc 1 M, ‖β n‖ ^ 2 = ∑ i ∈ S, ‖F i‖ ^ 2 := by
    rw [hsq fun i => ‖F i‖ ^ 2]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hβ]
    split_ifs <;> simp
  have h2 : ∑ n ∈ Finset.Icc 1 M, ‖β n‖ ^ 2 * n = ∑ i ∈ S, ‖F i‖ ^ 2 * (i.1 : ℕ) := by
    rw [hsq fun i => ‖F i‖ ^ 2 * (i.1 : ℕ)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hβ]
    split_ifs <;> simp
  have hint : ∫ t in T..2 * T, ‖∑ i ∈ S, F i * cexp (↑(criticalLineFrequency i * t) * I)‖ ^ 2 =
      2⁻¹ * ∫ t in 2 * T..2 * (2 * T), ‖Φ t‖ ^ 2 := by
    simp_rw [hpt]
    have h2 := intervalIntegral.integral_comp_mul_left (fun t => ‖Φ t‖ ^ 2)
      (two_ne_zero (α := ℝ)) (a := T) (b := 2 * T)
    simp only [smul_eq_mul] at h2
    rw [h2]
  have hmv := hC M β (2 * T) (2 * T)
  rw [show 2 * T + 2 * T = 2 * (2 * T) by ring, ← Finset.sum_mul, h1, h2] at hmv
  rw [hint]
  have hb := (abs_le.mp hmv).2
  have hS0 : 0 ≤ ∑ i ∈ S, ‖F i‖ ^ 2 * (i.1 : ℕ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hC' : C * ∑ i ∈ S, ‖F i‖ ^ 2 * (i.1 : ℕ) ≤ |C| * ∑ i ∈ S, ‖F i‖ ^ 2 * (i.1 : ℕ) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hS0
  have : (∫ t in 2 * T..2 * (2 * T), ‖∑ n ∈ Finset.Icc 1 M, β n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) =
      ∫ t in 2 * T..2 * (2 * T), ‖Φ t‖ ^ 2 := rfl
  rw [this] at hb
  rw [show |C| / 2 * ∑ i ∈ S, ‖F i‖ ^ 2 * (i.1 : ℕ) =
    2⁻¹ * (|C| * ∑ i ∈ S, ‖F i‖ ^ 2 * (i.1 : ℕ)) by ring]
  linarith

theorem integral_norm_le_of_sq {f : ℝ → ℂ} (hf : Continuous f) {T η : ℝ} (hT : 0 ≤ T)
    (hη : 0 < η) :
    ∫ t in T..2 * T, ‖f t‖ ≤ T * (η / 2) + (2 * η)⁻¹ * ∫ t in T..2 * T, ‖f t‖ ^ 2 := by
  have hle : ∀ t, ‖f t‖ ≤ η / 2 + (2 * η)⁻¹ * ‖f t‖ ^ 2 := fun t => by
    have h := sq_nonneg (‖f t‖ - η)
    rw [show η / 2 + (2 * η)⁻¹ * ‖f t‖ ^ 2 = ‖f t‖ + (2 * η)⁻¹ * (‖f t‖ - η) ^ 2 by
      field_simp; ring]
    have : 0 ≤ (2 * η)⁻¹ * (‖f t‖ - η) ^ 2 := by positivity
    linarith
  have hc1 : Continuous fun t => ‖f t‖ := hf.norm
  have hc2 : Continuous fun t => η / 2 + (2 * η)⁻¹ * ‖f t‖ ^ 2 := by fun_prop
  refine (intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _) fun t _ => hle t).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun t => (2 * η)⁻¹ * ‖f t‖ ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

theorem exists_integral_norm_sub_head_le (Ea : EulerLogCoefficients a)
    (Eb : EulerLogCoefficients b) (hra : RamanujanBound a) (hrb : RamanujanBound b)
    (ha : a 1 = 1) (hb : b 1 = 1) {A : ℝ} (hA : 0 < A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∫ t in T..2 * T, ‖∑ i ∈ primePowerFinset (A * Real.log T),
          criticalLineCoeff Ea Eb (A * Real.log T) i *
            cexp (↑(criticalLineFrequency i * t) * I) -
        ∑ i ∈ truncatedPrimePowers (A * Real.log T) N, criticalLineCoeff Ea Eb (A * Real.log T) i *
            cexp (↑(criticalLineFrequency i * t) * I)‖ ≤ δ * T := by
  set g3 : Nat.Primes × ℕ → ℝ := fun i =>
    (if 3 ≤ i.2 + 1 then ‖Ea.coeff i.1 (i.2 + 1)‖ * ((i.1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (i.2 + 1)
      else 0) +
    (if 3 ≤ i.2 + 1 then ‖Eb.coeff i.1 (i.2 + 1)‖ * ((i.1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (i.2 + 1)
      else 0) with hg3
  have hg3s : Summable g3 :=
    (Ea.summable_norm_coeff_mul hra ha (k₀ := 3) (σ := 1 / 2) (by linarith [Ea.θ_lt])
      (by norm_num)).add
    (Eb.summable_norm_coeff_mul hrb hb (k₀ := 3) (σ := 1 / 2) (by linarith [Eb.θ_lt])
      (by norm_num))
  have hg30 : ∀ i, 0 ≤ g3 i := fun i => by
    simp only [hg3]
    split_ifs <;> positivity
  have hG1 := summable_squareCoeffBound Ea Eb hra hrb ha hb (θ := 1) one_pos
  have hG10 := squareCoeffBound_nonneg Ea Eb 1
  have hδ4 : 0 < δ / 4 := by positivity
  have hδ64 : 0 < δ ^ 2 / 64 := by positivity
  obtain ⟨N, hN3, hN2⟩ := (((tendsto_tsum_tail hg3s hg30).eventually (ge_mem_nhds hδ4)).and
    ((tendsto_tsum_tail hG1 hG10).eventually (ge_mem_nhds hδ64))).exists
  set θ : ℝ := 1 / (2 * A) with hθ
  have hθ0 : 0 < θ := by positivity
  have hGθ := summable_squareCoeffBound Ea Eb hra hrb ha hb hθ0
  set KE := ∑' i, squareCoeffBound Ea Eb θ i with hKE
  have hKE0 : 0 ≤ KE := tsum_nonneg (squareCoeffBound_nonneg Ea Eb θ)
  obtain ⟨Cm, hCm0, hCm⟩ := exists_integral_norm_sq_le
  refine ⟨N, max 1 ((4 * Cm * KE / δ ^ 2) ^ 2), fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 ≤ T := by linarith
  set R := A * Real.log T with hR
  have hR0 : 0 ≤ R := mul_nonneg hA.le (Real.log_nonneg hT1)
  obtain ⟨e, he⟩ : ∃ e : Nat.Primes × ℕ → ℝ → ℂ, ∀ i t,
      e i t = criticalLineCoeff Ea Eb R i * cexp (↑(criticalLineFrequency i * t) * I) :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← he]
  obtain ⟨rest, hrest⟩ : ∃ rest : Finset (Nat.Primes × ℕ), rest = (primePowerFinset R).filter
      fun i => ¬(i.2 = 0 ∨ (i.1 : ℕ) ^ (i.2 + 1) ≤ N) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : Finset (Nat.Primes × ℕ), S2 = rest.filter fun i => i.2 = 1 :=
    ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S3 : Finset (Nat.Primes × ℕ), S3 = rest.filter fun i => ¬i.2 = 1 :=
    ⟨_, rfl⟩
  have hdec : ∀ t, ∑ i ∈ primePowerFinset R, e i t - ∑ i ∈ truncatedPrimePowers R N, e i t =
      ∑ i ∈ S2, e i t + ∑ i ∈ S3, e i t := by
    intro t
    rw [hS2, hS3, Finset.sum_filter_add_sum_filter_not, hrest, truncatedPrimePowers,
      ← Finset.sum_filter_add_sum_filter_not (primePowerFinset R)
        (fun i => i.2 = 0 ∨ (i.1 : ℕ) ^ (i.2 + 1) ≤ N)]
    ring
  have hrestmem : ∀ i ∈ rest, i.2 ≠ 0 ∧ N < (i.1 : ℕ) ^ (i.2 + 1) ∧
      i ∈ primePowerFinset R := fun i hi => by
    rw [hrest, Finset.mem_filter, not_or, not_le] at hi
    exact ⟨hi.2.1, hi.2.2, hi.1⟩
  have hS3b : ∀ t, ‖∑ i ∈ S3, e i t‖ ≤ δ / 4 := by
    intro t
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (le_trans (sum_le_tsum_tail hg3s hg30 N S3 fun i hi => ?_) hN3)
    · refine Finset.sum_le_sum fun i hi => ?_
      rw [hS3, Finset.mem_filter] at hi
      obtain ⟨h0, -, -⟩ := hrestmem i hi.1
      have h3 : 3 ≤ i.2 + 1 := by have := hi.2; omega
      rw [he, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      refine (norm_criticalLineCoeff_le Ea Eb R i).trans (le_of_eq ?_)
      simp only [hg3, ite_eq_left h3]
      ring
    · rw [hS3, Finset.mem_filter] at hi
      exact (hrestmem i hi.1).2.1
  have hS2mem : ∀ i ∈ S2, i.2 = 1 ∧ N < (i.1 : ℕ) ^ (i.2 + 1) ∧
      (i.1 : ℕ) ≤ ⌊Real.exp R⌋₊ := fun i hi => by
    rw [hS2, Finset.mem_filter] at hi
    obtain ⟨-, hN, hpp⟩ := hrestmem i hi.1
    refine ⟨hi.2, hN, ?_⟩
    have := (mem_primePowerFinset.mp hpp).1
    omega
  have hsqcoeff : ∀ i ∈ S2, ‖criticalLineCoeff Ea Eb R i‖ ^ 2 ≤
      (‖Ea.coeff i.1 2‖ + ‖Eb.coeff i.1 2‖) ^ 2 * ((i.1 : ℝ) ^ (-(1 + 1 : ℝ))) := by
    intro i hi
    have h1 := (hS2mem i hi).1
    have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.1.2.pos
    have hc := norm_criticalLineCoeff_le Ea Eb R i
    rw [h1, rpow_neg_half_sq hp] at hc
    have e2 : (i.1 : ℝ) ^ (-(1 + 1 : ℝ)) = ((i.1 : ℝ)⁻¹) ^ 2 := by
      rw [show (-(1 + 1 : ℝ)) = ((2 : ℕ) : ℝ) * (-1) by norm_num, Real.rpow_mul hp.le]
      simp [Real.rpow_neg_one]
    rw [e2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hc 2
  have hτ2 : ∑ i ∈ S2, ‖criticalLineCoeff Ea Eb R i‖ ^ 2 ≤ δ ^ 2 / 64 := by
    refine le_trans ?_ (le_trans (sum_le_tsum_tail hG1 hG10 N S2 fun i hi =>
      (hS2mem i hi).2.1) hN2)
    refine Finset.sum_le_sum fun i hi => (hsqcoeff i hi).trans (le_of_eq ?_)
    simp only [squareCoeffBound, ite_eq_left (hS2mem i hi).1]
  have hMθ : ((⌊Real.exp R⌋₊ : ℕ) : ℝ) ^ θ ≤ Real.sqrt T := by
    have h1 : ((⌊Real.exp R⌋₊ : ℕ) : ℝ) ≤ Real.exp R := Nat.floor_le (Real.exp_pos R).le
    have h2 : Real.exp R ^ θ = Real.sqrt T := by
      rw [← Real.exp_mul, hR, hθ, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
      congr 1
      field_simp
    rw [← h2]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hθ0.le
  have hE : ∑ i ∈ S2, ‖criticalLineCoeff Ea Eb R i‖ ^ 2 * ((i.1 : ℕ) : ℝ) ≤
      Real.sqrt T * KE := by
    have hle : ∀ i ∈ S2, ‖criticalLineCoeff Ea Eb R i‖ ^ 2 * ((i.1 : ℕ) : ℝ) ≤
        Real.sqrt T * squareCoeffBound Ea Eb θ i := by
      intro i hi
      have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.1.2.pos
      have hpM : ((i.1 : ℕ) : ℝ) ≤ ((⌊Real.exp R⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast (hS2mem i hi).2.2
      have hpθ : (i.1 : ℝ) ^ θ ≤ Real.sqrt T :=
        (Real.rpow_le_rpow hp.le hpM hθ0.le).trans hMθ
      have h1 := mul_le_mul_of_nonneg_right (hsqcoeff i hi) hp.le
      have e1 : (i.1 : ℝ) ^ (-(1 + 1 : ℝ)) * (i.1 : ℝ) =
          (i.1 : ℝ) ^ θ * (i.1 : ℝ) ^ (-(1 + θ)) := by
        rw [← Real.rpow_add hp, ← Real.rpow_add_one hp.ne']
        congr 1
        ring
      rw [mul_assoc, e1] at h1
      simp only [squareCoeffBound, ite_eq_left (hS2mem i hi).1]
      refine h1.trans ?_
      have h0 : 0 ≤ (‖Ea.coeff i.1 2‖ + ‖Eb.coeff i.1 2‖) ^ 2 * (i.1 : ℝ) ^ (-(1 + θ)) := by
        positivity
      calc (‖Ea.coeff i.1 2‖ + ‖Eb.coeff i.1 2‖) ^ 2 *
            ((i.1 : ℝ) ^ θ * (i.1 : ℝ) ^ (-(1 + θ)))
          = (i.1 : ℝ) ^ θ * ((‖Ea.coeff i.1 2‖ + ‖Eb.coeff i.1 2‖) ^ 2 *
            (i.1 : ℝ) ^ (-(1 + θ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpθ h0
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hGθ.sum_le_tsum S2 fun i _ =>
      squareCoeffBound_nonneg Ea Eb θ i) (Real.sqrt_nonneg T)
  have hms := hCm ⌊Real.exp R⌋₊ S2 (criticalLineCoeff Ea Eb R) T
    (fun i hi => (hS2mem i hi).1) (fun i hi => (hS2mem i hi).2.2) hT0
  simp only [← he] at hms
  have hcont2 : Continuous fun t => ∑ i ∈ S2, e i t := by
    simp only [he]
    fun_prop
  have hcont3 : Continuous fun t => ∑ i ∈ S3, e i t := by
    simp only [he]
    fun_prop
  have hamgm := integral_norm_le_of_sq hcont2 hT0 hδ4
  have hsplit : ∫ t in T..2 * T, ‖∑ i ∈ primePowerFinset R, e i t -
      ∑ i ∈ truncatedPrimePowers R N, e i t‖ ≤
      (∫ t in T..2 * T, ‖∑ i ∈ S2, e i t‖) + T * (δ / 4) := by
    simp_rw [hdec]
    refine (intervalIntegral.integral_mono_on (by linarith)
      ((hcont2.add hcont3).norm.intervalIntegrable _ _)
      ((hcont2.norm.add continuous_const).intervalIntegrable _ _)
      fun t _ => (norm_add_le _ _).trans (add_le_add le_rfl (hS3b t))).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (hcont2.norm.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hsqrt : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0
  have hsT : 4 * Cm * KE / δ ^ 2 ≤ Real.sqrt T := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * Cm * KE / δ ^ 2)]
    exact Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hT)
  have hfinal : Cm * (Real.sqrt T * KE) * (2 * (δ / 4))⁻¹ ≤ δ / 2 * T := by
    have h1 : Cm * (Real.sqrt T * KE) * (2 * (δ / 4))⁻¹ =
        δ / 2 * Real.sqrt T * (4 * Cm * KE / δ ^ 2) := by
      field_simp
    rw [h1]
    calc δ / 2 * Real.sqrt T * (4 * Cm * KE / δ ^ 2) ≤ δ / 2 * Real.sqrt T * Real.sqrt T :=
          mul_le_mul_of_nonneg_left hsT (by positivity)
      _ = δ / 2 * T := by rw [mul_assoc, hsqrt]
  have hmsb : ∫ t in T..2 * T, ‖∑ i ∈ S2, e i t‖ ^ 2 ≤ T * (δ ^ 2 / 64) +
      Cm * (Real.sqrt T * KE) :=
    hms.trans (add_le_add (mul_le_mul_of_nonneg_left hτ2 hT0)
      (mul_le_mul_of_nonneg_left hE hCm0))
  have hinv : (2 * (δ / 4))⁻¹ * (T * (δ ^ 2 / 64)) = T * (δ / 32) := by
    field_simp
    ring
  have hfin2 := mul_le_mul_of_nonneg_left hmsb (by positivity : (0 : ℝ) ≤ (2 * (δ / 4))⁻¹)
  rw [mul_add, hinv] at hfin2
  have : Cm * (Real.sqrt T * KE) * (2 * (δ / 4))⁻¹ =
      (2 * (δ / 4))⁻¹ * (Cm * (Real.sqrt T * KE)) := by ring
  rw [← this] at hfin2
  nlinarith

end B0123
