module

public import B0198.RamifiedCharacters.Core.PrimeCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem sum_subsets_prod_le_ite {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (P : Finset ι) (k : ℕ) :
    ∑ U ∈ P.powerset, (if U.card ≤ k then ∏ i ∈ U, x i else 0) ≤ (1 + ∑ i ∈ P, x i) ^ k := by
  induction P using Finset.induction_on generalizing k with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.sum_insert ha]
    have h2 : ∑ t ∈ s.powerset,
        (if (insert a t).card ≤ k then ∏ i ∈ insert a t, x i else 0) =
        ∑ t ∈ s.powerset, (if t.card + 1 ≤ k then x a * ∏ i ∈ t, x i else 0) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.1 ht h)
      rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat]
    rw [h2]
    have hs : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ => hx i
    cases k with
    | zero =>
      have h0 : ∑ t ∈ s.powerset, (if t.card + 1 ≤ 0 then x a * ∏ i ∈ t, x i else 0) = 0 :=
        Finset.sum_eq_zero fun t _ => ite_eq_right (by omega)
      rw [h0, add_zero, pow_zero]
      simpa only [pow_zero] using ih 0
    | succ j =>
      have h1 : ∑ t ∈ s.powerset, (if t.card + 1 ≤ j + 1 then x a * ∏ i ∈ t, x i else 0) =
          x a * ∑ t ∈ s.powerset, (if t.card ≤ j then ∏ i ∈ t, x i else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : t.card ≤ j
        · rw [ite_eq_left (by omega), ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]
      rw [h1]
      have hA := ih (j + 1)
      have hB := mul_le_mul_of_nonneg_left (ih j) (hx a)
      have hC : (1 + ∑ i ∈ s, x i) ^ j ≤ (1 + (x a + ∑ i ∈ s, x i)) ^ j :=
        pow_le_pow_left₀ (by linarith) (by linarith [hx a]) j
      calc _ ≤ (1 + ∑ i ∈ s, x i) ^ (j + 1) + x a * (1 + ∑ i ∈ s, x i) ^ j := add_le_add hA hB
        _ = (1 + ∑ i ∈ s, x i) ^ j * (1 + (x a + ∑ i ∈ s, x i)) := by ring
        _ ≤ (1 + (x a + ∑ i ∈ s, x i)) ^ j * (1 + (x a + ∑ i ∈ s, x i)) :=
          mul_le_mul_of_nonneg_right hC (by linarith [hx a])
        _ = (1 + (x a + ∑ i ∈ s, x i)) ^ (j + 1) := by ring

theorem sum_subsets_prod_le {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (P : Finset ι) (k : ℕ) :
    ∑ U ∈ P.powerset with U.card ≤ k, ∏ i ∈ U, x i ≤ (1 + ∑ i ∈ P, x i) ^ k := by
  rw [Finset.sum_filter]
  exact sum_subsets_prod_le_ite x hx P k

variable {F : Type} [Field F] [NumberField F]

theorem finite_primes_le (Y : ℝ) : ({p : PrimeIdeal F | primeNorm p ≤ Y} : Set _).Finite := by
  have h := (finite_supports (F := F) Y).preimage
    (f := fun p : PrimeIdeal F => ({p} : Finset (PrimeIdeal F)))
    (fun p _ p' _ e => Finset.singleton_injective e)
  refine h.subset fun p hp => ?_
  change ∏ q ∈ {p}, primeNorm q ≤ Y
  rw [Finset.prod_singleton]
  exact hp

theorem mem_primesUpTo {Y : ℝ} (hY : 0 ≤ Y) {p : PrimeIdeal F} :
    p ∈ primesUpTo F Y ↔ primeNorm p ≤ Y := by
  unfold primesUpTo primeNorm
  rw [Set.Finite.mem_toFinset]
  exact Nat.le_floor_iff hY

theorem absNorm_ne_zero (p : PrimeIdeal F) : Ideal.absNorm p.asIdeal ≠ 0 := by
  intro h
  have h1 := one_le_primeNorm p
  unfold primeNorm at h1
  rw [h] at h1
  norm_num at h1

theorem exists_sum_inv_primeNorm_le : ∃ c : ℝ, 0 < c ∧ ∀ Y : ℝ, 1 ≤ Y →
    ∑ p ∈ primesUpTo F Y, (primeNorm p)⁻¹ ≤ c * (1 + Real.log Y) := by
  classical
  obtain ⟨c, hc, hcount⟩ := exists_card_primes_le (F := F)
  refine ⟨4 * c, by positivity, fun Y hY => ?_⟩
  set T := primesUpTo F Y
  set J := Nat.log 2 ⌊Y⌋₊
  have hmaps : ∀ p ∈ T, Nat.log 2 (Ideal.absNorm p.asIdeal) ∈ Finset.range (J + 1) := by
    intro p hp
    rw [Finset.mem_range, Nat.lt_add_one_iff]
    apply Nat.log_mono_right
    have h : primeNorm p ≤ Y := (mem_primesUpTo (by linarith)).1 hp
    unfold primeNorm at h
    exact Nat.le_floor h
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ i ∈ Finset.range (J + 1),
      ∑ p ∈ T with Nat.log 2 (Ideal.absNorm p.asIdeal) = i, (primeNorm p)⁻¹ ≤ 2 * c := by
    intro i _
    have hle : ∀ p ∈ T.filter (fun p => Nat.log 2 (Ideal.absNorm p.asIdeal) = i),
        (primeNorm p)⁻¹ ≤ ((2 : ℝ) ^ i)⁻¹ := by
      intro p hp
      have hpi := (Finset.mem_filter.1 hp).2
      have h1 : 2 ^ i ≤ Ideal.absNorm p.asIdeal := by
        rw [← hpi]
        exact Nat.pow_log_le_self 2 (absNorm_ne_zero p)
      apply inv_anti₀ (by positivity)
      unfold primeNorm
      exact_mod_cast h1
    have hsub : (↑(T.filter fun p => Nat.log 2 (Ideal.absNorm p.asIdeal) = i) :
        Set (PrimeIdeal F)) ⊆ {p | primeNorm p ≤ 2 ^ (i + 1)} := by
      intro p hp
      have hpi := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
      have h2 : Ideal.absNorm p.asIdeal < 2 ^ (i + 1) := by
        rw [← hpi]
        exact Nat.lt_pow_succ_log_self (by norm_num) _
      change primeNorm p ≤ 2 ^ (i + 1)
      unfold primeNorm
      exact_mod_cast h2.le
    have hn := Set.ncard_le_ncard hsub (finite_primes_le _)
    rw [Set.ncard_coe_finset] at hn
    have hcard : ((T.filter fun p => Nat.log 2 (Ideal.absNorm p.asIdeal) = i).card : ℝ) ≤
        c * 2 ^ (i + 1) :=
      calc _ ≤ (({p : PrimeIdeal F | primeNorm p ≤ 2 ^ (i + 1)} : Set _).ncard : ℝ) := by
            exact_mod_cast hn
        _ ≤ c * 2 ^ (i + 1) := hcount _ (one_le_pow₀ (by norm_num))
    calc ∑ p ∈ T with Nat.log 2 (Ideal.absNorm p.asIdeal) = i, (primeNorm p)⁻¹
        ≤ ∑ p ∈ T with Nat.log 2 (Ideal.absNorm p.asIdeal) = i, ((2 : ℝ) ^ i)⁻¹ :=
          Finset.sum_le_sum hle
      _ = (T.filter fun p => Nat.log 2 (Ideal.absNorm p.asIdeal) = i).card *
          ((2 : ℝ) ^ i)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ c * 2 ^ (i + 1) * ((2 : ℝ) ^ i)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * c * ((2 : ℝ) ^ i * ((2 : ℝ) ^ i)⁻¹) := by ring
      _ = 2 * c := by rw [mul_inv_cancel₀ (by positivity), mul_one]
  have hJ : (J : ℝ) * Real.log 2 ≤ Real.log Y := by
    have hfl : ⌊Y⌋₊ ≠ 0 := (Nat.floor_pos.2 hY).ne'
    have h1 : ((2 ^ J : ℕ) : ℝ) ≤ Y :=
      le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hfl) (Nat.floor_le (by linarith))
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hJ2 : (J : ℝ) ≤ 2 * Real.log Y := by nlinarith
  calc ∑ i ∈ Finset.range (J + 1),
        ∑ p ∈ T with Nat.log 2 (Ideal.absNorm p.asIdeal) = i, (primeNorm p)⁻¹
      ≤ ∑ i ∈ Finset.range (J + 1), 2 * c := Finset.sum_le_sum hfib
    _ = ((J : ℝ) + 1) * (2 * c) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 4 * c * (1 + Real.log Y) := by nlinarith [mul_le_mul_of_nonneg_left hJ2 hc.le]

theorem exists_sum_subsets_inv_le : ∃ c : ℝ, 0 < c ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ k : ℕ,
    ∑ U ∈ (primesUpTo F Y).powerset with U.card ≤ k, ∏ q ∈ U, (primeNorm q)⁻¹ ≤
      (1 + c * (1 + Real.log Y)) ^ k := by
  classical
  obtain ⟨c, hc, h⟩ := exists_sum_inv_primeNorm_le (F := F)
  refine ⟨c, hc, fun Y hY k => ?_⟩
  refine (sum_subsets_prod_le (fun q => (primeNorm q)⁻¹)
    (fun q => inv_nonneg.2 (le_trans zero_le_one (one_le_primeNorm q))) _ k).trans ?_
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (Finset.sum_nonneg fun q _ =>
    inv_nonneg.2 (le_trans zero_le_one (one_le_primeNorm q)))) (by linarith [h Y hY]) k

end B0198.Moment
