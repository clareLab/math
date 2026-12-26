module

public import B0138.Bias.Count
public import B0138.Rank.Linear
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace B0138

open Finset B0055

variable {K W : Type} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup W] [Module K W]
  [Fintype W]

noncomputable def kernelCount (T : (Fin 4 → W) →ₘₗ[K] K) : ℕ :=
  #(univ.filter fun h : Fin 3 → W => ∀ y, T (Fin.snoc h y) = 0)

def AnalyticRankLE (T : (Fin 4 → W) →ₘₗ[K] K) (s : ℝ) : Prop :=
  (Fintype.card W : ℝ) ^ 3 ≤ (Fintype.card K : ℝ) ^ s * kernelCount T

theorem half_le_of_analyticRankLE {T : (Fin 4 → W) →ₘₗ[K] K} {r : ℝ}
    (hq : 9 ≤ Fintype.card K) (hT : T ≠ 0) (hr : AnalyticRankLE T r) : 1 / 2 ≤ r := by
  by_contra hlt
  push Not at hlt
  have h1 := card_mul_kernelCount_le T hT
  have h1' : (Fintype.card K : ℝ) * kernelCount T ≤ 3 * (Fintype.card W : ℝ) ^ 3 := by
    simp only [kernelCount]
    exact_mod_cast h1
  unfold AnalyticRankLE at hr
  have hq9 : (9 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq
  have hX : 0 < (Fintype.card W : ℝ) ^ 3 := by
    have : 0 < Fintype.card W := Fintype.card_pos
    positivity
  set q : ℝ := (Fintype.card K : ℝ)
  set Z : ℝ := (kernelCount T : ℝ)
  set X : ℝ := (Fintype.card W : ℝ) ^ 3
  have hq1 : 1 < q := by linarith
  have hqr : 0 < q ^ r := Real.rpow_pos_of_pos (by linarith) r
  have h2 : q * X ≤ q ^ r * (3 * X) := by
    calc q * X ≤ q * (q ^ r * Z) := by gcongr
      _ = q ^ r * (q * Z) := by ring
      _ ≤ q ^ r * (3 * X) := by gcongr
  have h3 : q ≤ 3 * q ^ r := by
    have h4 : q * X ≤ (3 * q ^ r) * X := by linarith
    exact le_of_mul_le_mul_right h4 hX
  have h5 : q ^ r < Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hq1 hlt
  have h6 : 3 ≤ Real.sqrt q := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h9]
    exact Real.sqrt_le_sqrt hq9
  have h7 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (by linarith)
  nlinarith

omit [Fintype K] [DecidableEq K] [Fintype W] in
theorem partitionRankLE_add {d : ℕ} (hd : 2 ≤ d) {f g : (Fin d → W) → K} {a b : ℕ}
    (hf : Statements.PartitionRankLE f a) (hg : Statements.PartitionRankLE g b) :
    Statements.PartitionRankLE (fun h => f h + g h) (a + b) :=
  partitionRankLE_of_decompOn hd ((decompOn_of_partitionRankLE hf Set.univ).add
    (decompOn_of_partitionRankLE hg Set.univ))

omit [Fintype K] [DecidableEq K] [Fintype W] in
theorem partitionRankLE_zero {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    Statements.PartitionRankLE ⇑(0 : (Fin d → W) →ₘₗ[K] K) r :=
  partitionRankLE_mono hd (partitionRankLE_congr (partitionRankLE_of_decompOn hd DecompOn.zero)
    fun _ => rfl) (Nat.zero_le r)

theorem partitionRankLE_of_halving (C : ℕ) (hq : 9 ≤ Fintype.card K)
    (hstep : ∀ (T : (Fin 4 → W) →ₘₗ[K] K) (r : ℝ), T ≠ 0 → 0 ≤ r → AnalyticRankLE T r →
      ∃ T' : (Fin 4 → W) →ₘₗ[K] K, AnalyticRankLE T' (r / 2) ∧
        Statements.PartitionRankLE ⇑(T - T') ⌊C * r⌋₊)
    (T : (Fin 4 → W) →ₘₗ[K] K) (r : ℝ) (hr : 0 ≤ r) (hT : AnalyticRankLE T r) :
    Statements.PartitionRankLE ⇑T ⌊2 * C * r⌋₊ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * r < 2 ^ n := pow_unbounded_of_one_lt (2 * r) (by norm_num)
  induction n generalizing T r with
  | zero =>
    have h0 : T = 0 := by
      by_contra hT0
      have := half_le_of_analyticRankLE hq hT0 hT
      rw [pow_zero] at hn
      linarith
    subst h0
    exact partitionRankLE_zero (by norm_num) _
  | succ n ih =>
    by_cases hT0 : T = 0
    · subst hT0
      exact partitionRankLE_zero (by norm_num) _
    obtain ⟨T', hT', hPR⟩ := hstep T r hT0 hr hT
    have hr2 : 0 ≤ r / 2 := by positivity
    have h' := ih T' (r / 2) hr2 hT' (by rw [pow_succ] at hn; linarith)
    have hsum := partitionRankLE_add (by norm_num) hPR h'
    have hx : 0 ≤ (C : ℝ) * r := by positivity
    have hfl : ⌊(C : ℝ) * r⌋₊ + ⌊2 * (C : ℝ) * (r / 2)⌋₊ ≤ ⌊2 * (C : ℝ) * r⌋₊ := by
      have he : (2 : ℝ) * C * (r / 2) = C * r := by ring
      rw [he]
      refine Nat.le_floor ?_
      push_cast
      have := Nat.floor_le hx
      linarith
    refine partitionRankLE_mono (by norm_num) (partitionRankLE_congr hsum fun h => ?_) hfl
    simp

theorem analyticRankLE_iff {n : ℕ} (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (s : ℝ) :
    AnalyticRankLE T s ↔ ((Fintype.card K : ℝ) ^ n) ^ 3 ≤ (Fintype.card K : ℝ) ^ s *
      #(univ.filter fun h : Fin 3 → Fin n → K => ∀ y, T (Fin.snoc h y) = 0) := by
  unfold AnalyticRankLE kernelCount
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

theorem largeFieldLinearRankBound_of_halving (Q C : ℕ) (hQ : 9 ≤ Q)
    (hstep : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ)
      (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (r : ℝ), Q ≤ Fintype.card K → T ≠ 0 → 0 ≤ r →
      AnalyticRankLE T r → ∃ T' : (Fin 4 → Fin n → K) →ₘₗ[K] K, AnalyticRankLE T' (r / 2) ∧
        Statements.PartitionRankLE ⇑(T - T') ⌊C * r⌋₊) :
    LargeFieldLinearRankBound Q (2 * C) := by
  intro K _ _ _ n T s hq hs hT
  have h := partitionRankLE_of_halving C (hQ.trans hq) (fun T r hT0 hr hTr =>
    hstep K n T r hq hT0 hr hTr) T s hs ((analyticRankLE_iff T s).2 hT)
  push_cast
  exact h

end B0138
