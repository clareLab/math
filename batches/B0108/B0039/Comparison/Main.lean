module

public import B0039.Comparison.Variance
public import B0039.Comparison.WalkEntropy
public import B0039.Comparison.Coloring
public import B0039.Comparison.Corollary

@[expose] public section

namespace B0039

open Real

noncomputable section

section Comparison

theorem logb_nat_le (n : ℕ) : Real.logb 2 n ≤ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have h2 : Real.logb 2 ((2 : ℝ) ^ n) = n := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    calc Real.logb 2 n ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h) h1
      _ = n := h2

def truncConst : ℝ := 221608 * 5952 * (8 * 5952 + 2)

def kernelConst : ℝ := 68 * truncConst + 2

theorem one_le_truncConst : (1 : ℝ) ≤ truncConst := by
  unfold truncConst
  norm_num

theorem kernelConst_pos : (0 : ℝ) < kernelConst := by
  unfold kernelConst
  have := one_le_truncConst
  linarith

theorem kEnt_le_of_coloring (hH : NoHadamardExpanders) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {ν : Ω → ℝ} (hν : IsLaw ν) {P D : Matrix Ω Ω ℝ} (hP : IsStoch P) (hD : IsStoch D)
    (hPν : IsStat ν P) (hDν : IsStat ν D) (hsym : ∀ x y, ν x * D x y = ν y * D y x)
    {β : ℝ} (hβ1 : 1 ≤ β)
    (hcomp : ∀ (X : HadamardSpace) (f : Ω → X), kEnergy ν D f ≤ β * kEnergy ν P f)
    {r m k : ℕ} (hr2 : 2 ≤ r) (hm1 : 1 ≤ m) (hmH : entropy ν ≤ m)
    (hrL : Real.logb 2 m + Real.logb 2 (4 * m * β) ≤ r) (hk1 : 1 ≤ k)
    (hkfl : (r : ℝ) * kEnt ν D / 4 - 1 < k) (κ : (Fin r → Ω) → LampVal k)
    (G : Finset (Fin r → Ω))
    (hG : ∀ u ∈ G, ∀ z : LampVal k, 1 / qq k ≤
      4 * ∑ u', (∏ i, D (u i) (u' i)) * (if κ u' = z then 1 else 0))
    (hGm : 1 / 2 ≤ ∑ u ∈ G, resLaw ν u) :
    kEnt ν D ≤ kernelConst * β * (1 + kEnt ν P) := by
  have ha := kEnt_nonneg hν.1 hP
  have hTrunc := one_le_truncConst
  have hβa : 1 ≤ β * (1 + kEnt ν P) := by
    have h := mul_le_mul hβ1 (by linarith : (1 : ℝ) ≤ 1 + kEnt ν P) (by norm_num) (by linarith)
    linarith
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hv := lampVar_le_incrEnergy hν hP hD hPν hDν hsym hβ1 hcomp hr2 hm1 κ G hG hGm
  set T := 2 * ⌈(m : ℝ) * r * β⌉₊ with hT
  have hMβ : 1 ≤ (m : ℝ) * β := by
    have h := mul_le_mul hM hβ1 (by norm_num) (by linarith)
    linarith
  have hMR : 2 ≤ (m : ℝ) * r := by
    have h := mul_le_mul hM hR (by norm_num) (by linarith)
    linarith
  have hMRβ : 2 ≤ (m : ℝ) * r * β := by
    have h := mul_le_mul hMR hβ1 (by norm_num) (by linarith)
    linarith
  have hTle : (T : ℝ) ≤ 2 * ((m : ℝ) * r * β) + 2 := by
    rw [hT]
    push_cast
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (m : ℝ) * r * β)
    linarith
  have hT1 : 1 ≤ T := by
    have : 0 < ⌈(m : ℝ) * r * β⌉₊ := Nat.ceil_pos.2 (by linarith)
    omega
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hp : IsLaw (incr (cesaro (lampKernel (m := m) P κ) T) ν) :=
    isLaw_incr (isStoch_cesaro (isStoch_lampKernel hP (by omega) hm1 κ) (by omega)) hν
  have hkm : 1 ≤ k * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h7 := km_le_entropy hH hkm hp (by norm_num : (1 : ℝ) ≤ 5952) hv
  have h8 := incr_entropy hν hP hPν (by omega) hm1 κ hT1
  have hlogT : Real.logb 2 (T : ℝ) ≤ T := logb_nat_le T
  have hlogR : Real.logb 2 (r : ℝ) ≤ r := logb_nat_le r
  have hlogM : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hM
  have hlogT1 : 0 ≤ Real.logb 2 ((T : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have h4mβ : 0 < 4 * (m : ℝ) * β := mul_pos (by linarith) (by linarith)
  have hlogT1' : Real.logb 2 ((T : ℝ) + 1) ≤ Real.logb 2 (4 * m * β) + r := by
    have h1 : (T : ℝ) + 1 ≤ (4 * m * β) * r := by linarith
    calc Real.logb 2 ((T : ℝ) + 1) ≤ Real.logb 2 ((4 * m * β) * r) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) h1
      _ = Real.logb 2 (4 * m * β) + Real.logb 2 r :=
          Real.logb_mul h4mβ.ne' (by linarith : (0 : ℝ) < r).ne'
      _ ≤ Real.logb 2 (4 * m * β) + r := by linarith
  have hθ : (T : ℝ) * thetaL r ≤ (m : ℝ) * β + 1 := by
    unfold thetaL
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hQ : ((T : ℝ) * thetaL r + 1) * (r + Real.logb 2 m + Real.logb 2 ((T : ℝ) + 1)) ≤
      9 * ((m : ℝ) * r * β) := by
    have hθ0 : 0 ≤ (T : ℝ) * thetaL r := mul_nonneg (by linarith) (thetaL_pos (by omega)).le
    have h1 : (T : ℝ) * thetaL r + 1 ≤ (m : ℝ) * β + 2 := by linarith
    have h2 : (r : ℝ) + Real.logb 2 m + Real.logb 2 ((T : ℝ) + 1) ≤ 3 * r := by linarith
    have h3 := mul_le_mul h1 h2 (by linarith) (by linarith)
    have h4 : ((m : ℝ) * β + 2) * (3 * r) ≤ 9 * ((m : ℝ) * r * β) := by
      have h5 := mul_le_mul_of_nonneg_left hMβ (by linarith : (0 : ℝ) ≤ r)
      linarith
    linarith
  have hE : entropy (incr (cesaro (lampKernel (m := m) P κ) T) ν) + 1 ≤
      17 * ((m : ℝ) * r * β) * (1 + kEnt ν P) := by
    have h1 : (r : ℝ) * entropy ν ≤ (m : ℝ) * r * β := by
      have e1 := mul_le_mul_of_nonneg_left hmH (by linarith : (0 : ℝ) ≤ r)
      have e2 := mul_le_mul_of_nonneg_left hβ1 (by positivity : (0 : ℝ) ≤ (m : ℝ) * r)
      linarith
    have h2 : (T : ℝ) * (1 + kEnt ν P) ≤ 3 * ((m : ℝ) * r * β) * (1 + kEnt ν P) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : 0 ≤ (m : ℝ) * r * β * kEnt ν P := mul_nonneg (by linarith) ha
    linarith
  have hE0 : 0 ≤ entropy (incr (cesaro (lampKernel (m := m) P κ) T) ν) := entropy_nonneg_of_law hp
  have hkmC : ((k * m : ℕ) : ℝ) ≤
      truncConst * (entropy (incr (cesaro (lampKernel (m := m) P κ) T) ν) + 1) := by
    unfold truncConst
    linarith
  have hkM : (k : ℝ) * m ≤ (17 * truncConst * r * β * (1 + kEnt ν P)) * m := by
    have h1 := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ truncConst)
    push_cast at hkmC
    linarith
  have hkb : (k : ℝ) ≤ 17 * truncConst * r * β * (1 + kEnt ν P) :=
    le_of_mul_le_mul_right hkM (by linarith)
  have hfin : kEnt ν D * r < (68 * truncConst * β * (1 + kEnt ν P) + 2) * r := by
    have h1 : (r : ℝ) * kEnt ν D < 4 * k + 4 := by linarith
    linarith
  have hfin2 : kEnt ν D < 68 * truncConst * β * (1 + kEnt ν P) + 2 :=
    lt_of_mul_lt_mul_right hfin (by linarith)
  unfold kernelConst
  linarith

theorem kEnt_le_of_reversible (hH : NoHadamardExpanders) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {ν : Ω → ℝ} (hν : IsLaw ν) {P D : Matrix Ω Ω ℝ} (hP : IsStoch P) (hD : IsStoch D)
    (hPν : IsStat ν P) (hDν : IsStat ν D) (hsym : ∀ x y, ν x * D x y = ν y * D y x)
    {β : ℝ} (hβ1 : 1 ≤ β)
    (hcomp : ∀ (X : HadamardSpace) (f : Ω → X), kEnergy ν D f ≤ β * kEnergy ν P f) :
    kEnt ν D ≤ kernelConst * β * (1 + kEnt ν P) := by
  have ha := kEnt_nonneg hν.1 hP
  have hCpos := kernelConst_pos
  have hβa : 1 ≤ β * (1 + kEnt ν P) := by
    have h := mul_le_mul hβ1 (by linarith : (1 : ℝ) ≤ 1 + kEnt ν P) (by norm_num) (by linarith)
    linarith
  rcases le_or_gt (kEnt ν D) 0 with hh | hh
  · have : 0 ≤ kernelConst * β * (1 + kEnt ν P) := by
      rw [mul_assoc]
      exact mul_nonneg hCpos.le (by linarith)
    linarith
  obtain ⟨m, hm1, hmH⟩ : ∃ m : ℕ, 1 ≤ m ∧ entropy ν ≤ m := by
    refine ⟨⌈entropy ν⌉₊ + 1, by omega, ?_⟩
    have := Nat.le_ceil (entropy ν)
    push_cast
    linarith
  obtain ⟨R₀, hR₀⟩ := uniform_increments hν hD hh
  obtain ⟨r, hrR, hr2, hrL, hrh⟩ : ∃ r : ℕ, R₀ ≤ r ∧ 2 ≤ r ∧
      Real.logb 2 m + Real.logb 2 (4 * m * β) ≤ r ∧ 4 / kEnt ν D ≤ r := by
    refine ⟨R₀ + ⌈Real.logb 2 m + Real.logb 2 (4 * m * β)⌉₊ + ⌈4 / kEnt ν D⌉₊ + 2,
      by omega, by omega, ?_, ?_⟩
    · have h1 := Nat.le_ceil (Real.logb 2 m + Real.logb 2 (4 * m * β))
      have h2 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ ⌈4 / kEnt ν D⌉₊ := Nat.cast_nonneg _
      push_cast
      linarith
    · have h1 := Nat.le_ceil (4 / kEnt ν D)
      have h2 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ ⌈Real.logb 2 m + Real.logb 2 (4 * m * β)⌉₊ := Nat.cast_nonneg _
      push_cast
      linarith
  obtain ⟨κ, G, hG, hGm⟩ := hR₀ r hrR
  have hkfl : (r : ℝ) * kEnt ν D / 4 - 1 < (⌊(r : ℝ) * kEnt ν D / 4⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one ((r : ℝ) * kEnt ν D / 4)
    linarith
  have hk1 : 1 ≤ ⌊(r : ℝ) * kEnt ν D / 4⌋₊ := by
    apply Nat.le_floor
    have h1 : 4 ≤ (r : ℝ) * kEnt ν D := by
      have := (div_le_iff₀ hh).1 hrh
      linarith
    push_cast
    linarith
  exact kEnt_le_of_coloring hH hν hP hD hPν hDν hsym hβ1 hcomp hr2 hm1 hmH hrL hk1 hkfl κ G hG hGm

theorem kEnt_pairKernel_self {V : Type*} [Fintype V] [DecidableEq V] (ν : V → ℝ)
    (D : Matrix V V ℝ) :
    kEnt ν (pairKernel (fun p : V × V => ν p.1 * D p.1 p.2) ν) = kEnt ν D := by
  unfold kEnt
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ν x = 0
  · rw [hx, zero_mul, zero_mul]
  · congr 2
    funext y
    rw [pairKernel_apply, ite_eq_right hx]
    exact mul_div_cancel_left₀ (D x y) hx

theorem kernelEntropyComparison_of_noHadamardExpanders (hH : NoHadamardExpanders) :
    KernelEntropyComparison (2 * kernelConst) := by
  intro Ω _ _ ν P D β hν hP hD hPν hDν hβ hcomp
  have hw0 : ∀ p : Ω × Ω, 0 ≤ ν p.1 * D p.1 p.2 := fun p => mul_nonneg (hν.1 _) (hD.1 _ _)
  have hmw : ∀ x, marg (fun p : Ω × Ω => ν p.1 * D p.1 p.2) x = ν x := by
    intro x
    show ∑ y, ν x * D x y = ν x
    rw [← Finset.mul_sum, hD.2 x, mul_one]
  have hws0 := symm2_nonneg hw0
  have hmws : ∀ x, marg (symm2 (fun p : Ω × Ω => ν p.1 * D p.1 p.2)) x = ν x := by
    intro x
    show ∑ y, (ν x * D x y + ν y * D y x) / 2 = ν x
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hD.2 x, mul_one, hDν x]
    ring
  have hD' := isStoch_pairKernel hws0 hmws hν.1
  have hD'ν := isStat_pairKernel hws0 hmws (symm2_symm _)
  have hsym' : ∀ x y, ν x * pairKernel (symm2 (fun p : Ω × Ω => ν p.1 * D p.1 p.2)) ν x y =
      ν y * pairKernel (symm2 (fun p : Ω × Ω => ν p.1 * D p.1 p.2)) ν y x := by
    intro x y
    rw [mul_pairKernel hws0 hmws, mul_pairKernel hws0 hmws]
    exact symm2_symm _ x y
  have hcomp' : ∀ (X : HadamardSpace) (f : Ω → X),
      kEnergy ν (pairKernel (symm2 (fun p : Ω × Ω => ν p.1 * D p.1 p.2)) ν) f ≤
        β * kEnergy ν P f := by
    intro X f
    rw [kEnergy_pairKernel hws0 hmws, energy_symm2]
    have e : energy (fun p : Ω × Ω => ν p.1 * D p.1 p.2) f = kEnergy ν D f := by
      unfold energy kEnergy
      rfl
    rw [e]
    exact hcomp X f
  have hmain := kEnt_le_of_reversible hH hν hP hD' hPν hD'ν hsym' hβ hcomp'
  have hent : kEnt ν D ≤
      2 * kEnt ν (pairKernel (symm2 (fun p : Ω × Ω => ν p.1 * D p.1 p.2)) ν) := by
    rw [kEnt_pairKernel hmws]
    have h1 := condEntropy_symm2_ge hw0
    have h2 : kEnt ν D = condEntropy (fun p : Ω × Ω => ν p.1 * D p.1 p.2) := by
      rw [← kEnt_pairKernel hmw, kEnt_pairKernel_self]
    linarith
  calc kEnt ν D ≤ 2 * (kernelConst * β * (1 + kEnt ν P)) := by linarith
    _ = 2 * kernelConst * β * (1 + kEnt ν P) := by ring

theorem exists_entropyEnergyComparison (hH : NoHadamardExpanders) :
    ∃ C : ℝ, 0 < C ∧ EntropyEnergyComparison C := by
  have h0 := kernelConst_pos
  exact ⟨12 * (2 * kernelConst), by linarith,
    entropyEnergyComparison_of_kernelEntropyComparison (by linarith)
      (kernelEntropyComparison_of_noHadamardExpanders hH)⟩

end Comparison

end

end B0039
