module

public import B0101.SieveCount
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace B0101

open Finset

theorem sum_range_neg_one_pow_mul_choose (μ K : ℕ) :
    ∑ m ∈ range (K + 1), (-1 : ℝ) ^ m * ((μ + 1).choose m : ℝ) =
      (-1) ^ K * (μ.choose K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem abs_ite_sub_sum_choose_le (μ K : ℕ) :
    |(if μ = 0 then 1 else 0 : ℝ) - ∑ m ∈ range (K + 1), (-1 : ℝ) ^ m * (μ.choose m : ℝ)| ≤
      (μ.choose (K + 1) : ℝ) := by
  rcases μ with _ | μ
  · rw [sum_range_succ']
    simp
  · rw [sum_range_neg_one_pow_mul_choose, ite_eq_right (Nat.succ_ne_zero μ), zero_sub, abs_neg,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, Nat.choose_succ_succ,
      Nat.cast_add]
    have : (0 : ℝ) ≤ (μ.choose (K + 1) : ℝ) := Nat.cast_nonneg _
    linarith

theorem bonferroni_pointwise (ps : Finset ℕ) (Ω : ℕ → Finset ℕ) (K x : ℕ) :
    |(if ∀ p ∈ ps, x % p ∉ Ω p then 1 else 0 : ℝ) -
      ∑ D ∈ ps.powerset with #D ≤ K,
        (-1 : ℝ) ^ #D * (if ∀ p ∈ D, x % p ∈ Ω p then 1 else 0)| ≤
    ∑ D ∈ ps.powerset with #D = K + 1, (if ∀ p ∈ D, x % p ∈ Ω p then 1 else 0 : ℝ) := by
  set A := ps.filter (fun p => x % p ∈ Ω p) with hA
  have hsub : ∀ D ∈ ps.powerset, (∀ p ∈ D, x % p ∈ Ω p) ↔ D ⊆ A := by
    intro D hD
    rw [mem_powerset] at hD
    constructor
    · intro h p hp
      exact mem_filter.2 ⟨hD hp, h p hp⟩
    · intro h p hp
      exact (mem_filter.1 (h hp)).2
  have hAps : A ⊆ ps := filter_subset _ _
  have h1 : ∑ D ∈ ps.powerset with #D ≤ K,
      (-1 : ℝ) ^ #D * (if ∀ p ∈ D, x % p ∈ Ω p then 1 else 0) =
      ∑ m ∈ range (K + 1), (-1 : ℝ) ^ m * ((#A).choose m : ℝ) := by
    have e1 : ∑ D ∈ ps.powerset with #D ≤ K,
        (-1 : ℝ) ^ #D * (if ∀ p ∈ D, x % p ∈ Ω p then 1 else 0) =
        ∑ D ∈ A.powerset with #D ≤ K, (-1 : ℝ) ^ #D := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext D
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨hD, hK⟩, hc⟩
        exact ⟨(hsub D (mem_powerset.2 hD)).1 hc, hK⟩
      · rintro ⟨hD, hK⟩
        exact ⟨⟨hD.trans hAps, hK⟩, (hsub D (mem_powerset.2 (hD.trans hAps))).2 hD⟩
    rw [e1, ← sum_fiberwise_of_maps_to (g := card) (t := range (K + 1))
      (fun D hD => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hD).2))]
    refine sum_congr rfl fun m hm => ?_
    have hmK := mem_range.1 hm
    have e2 : {D ∈ {D ∈ A.powerset | #D ≤ K} | #D = m} = A.powersetCard m := by
      ext D
      simp only [mem_filter, mem_powerset, mem_powersetCard]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, h2⟩
    rw [e2, sum_congr rfl (fun D hD => by rw [(mem_powersetCard.1 hD).2]), sum_const,
      card_powersetCard, nsmul_eq_mul]
    ring
  have h2 : ∑ D ∈ ps.powerset with #D = K + 1,
      (if ∀ p ∈ D, x % p ∈ Ω p then 1 else 0 : ℝ) = ((#A).choose (K + 1) : ℝ) := by
    rw [sum_boole]
    congr 1
    rw [← card_powersetCard]
    congr 1
    ext D
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨⟨hD, hK⟩, hc⟩
      exact ⟨(hsub D (mem_powerset.2 hD)).1 hc, hK⟩
    · rintro ⟨hD, hK⟩
      exact ⟨⟨hD.trans hAps, hK⟩, (hsub D (mem_powerset.2 (hD.trans hAps))).2 hD⟩
  have h3 : (∀ p ∈ ps, x % p ∉ Ω p) ↔ #A = 0 := by
    rw [card_eq_zero, hA, filter_eq_empty_iff]
  rw [h1, h2]
  simp only [h3]
  exact abs_ite_sub_sum_choose_le (#A) K

theorem sum_prod_card_gt_le (ps : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ ps, 0 ≤ g p) (K : ℕ)
    {t : ℝ} (ht : 1 ≤ t) :
    ∑ D ∈ ps.powerset with ¬ #D ≤ K, ∏ p ∈ D, g p ≤
      Real.exp (t * ∑ p ∈ ps, g p) / t ^ (K + 1) := by
  have ht0 : 0 < t := by linarith
  have hprod : ∑ D ∈ ps.powerset, ∏ p ∈ D, (t * g p) = ∏ p ∈ ps, (1 + t * g p) :=
    (prod_one_add ps).symm
  have hexp : ∏ p ∈ ps, (1 + t * g p) ≤ Real.exp (t * ∑ p ∈ ps, g p) := by
    rw [mul_sum, Real.exp_sum]
    refine prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
    · have := mul_nonneg ht0.le (hg p hp)
      linarith
    · linarith [Real.add_one_le_exp (t * g p)]
  rw [le_div_iff₀ (pow_pos ht0 _)]
  calc (∑ D ∈ ps.powerset with ¬ #D ≤ K, ∏ p ∈ D, g p) * t ^ (K + 1)
      = ∑ D ∈ ps.powerset with ¬ #D ≤ K, t ^ (K + 1) * ∏ p ∈ D, g p := by
        rw [sum_mul]
        exact sum_congr rfl fun D _ => mul_comm _ _
    _ ≤ ∑ D ∈ ps.powerset with ¬ #D ≤ K, ∏ p ∈ D, (t * g p) := by
        refine sum_le_sum fun D hD => ?_
        rw [prod_mul_distrib, prod_const]
        obtain ⟨hD1, hD2⟩ := mem_filter.1 hD
        have hK : K + 1 ≤ #D := by omega
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hK)
          (prod_nonneg fun p hp => hg p (mem_powerset.1 hD1 hp))
    _ ≤ ∑ D ∈ ps.powerset, ∏ p ∈ D, (t * g p) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun D hD _ => prod_nonneg fun p hp => mul_nonneg ht0.le (hg p (mem_powerset.1 hD hp)))
    _ = ∏ p ∈ ps, (1 + t * g p) := hprod
    _ ≤ _ := hexp

theorem prod_one_sub_eq_sum (ps : Finset ℕ) (g : ℕ → ℝ) :
    ∏ p ∈ ps, (1 - g p) = ∑ D ∈ ps.powerset, (-1 : ℝ) ^ #D * ∏ p ∈ D, g p := by
  have e : ∏ p ∈ ps, (1 - g p) = ∏ p ∈ ps, (1 + -g p) := by simp_rw [sub_eq_add_neg]
  rw [e, prod_one_add]
  exact sum_congr rfl fun D _ => prod_neg g

noncomputable def sieveCount (Ω : ℕ → Finset ℕ) (ℓ r n N : ℕ) (D : Finset ℕ) : ℝ :=
  #{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ ∀ p ∈ D, x % p ∈ Ω p}

noncomputable def sieveDensity (Ω : ℕ → Finset ℕ) (D : Finset ℕ) : ℝ :=
  ∏ p ∈ D, ((#(Ω p) : ℝ) / p)

noncomputable def sieveWeight (Ω : ℕ → Finset ℕ) (D : Finset ℕ) : ℝ :=
  ∏ p ∈ D, (#(Ω p) : ℝ)

theorem sieve_bound (ps : Finset ℕ) (Ω : ℕ → Finset ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r n N K : ℕ)
    {t : ℝ} (ht : 1 ≤ t) (hprime : ∀ p ∈ ps, p.Prime) (hcop : ∀ p ∈ ps, Nat.Coprime p ℓ)
    (hΩ : ∀ p ∈ ps, Ω p ⊆ range p) :
    |(#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ ∀ p ∈ ps, x % p ∉ Ω p} : ℝ) -
        N / ℓ * ∏ p ∈ ps, (1 - (#(Ω p) : ℝ) / p)| ≤
      2 * (N / ℓ) * (Real.exp (t * ∑ p ∈ ps, (#(Ω p) : ℝ) / p) / t ^ (K + 1)) +
        ∑ D ∈ ps.powerset with #D ≤ K + 1, ∏ p ∈ D, (#(Ω p) : ℝ) := by
  have hc0 : (0 : ℝ) ≤ N / ℓ := by positivity
  have hg0 : ∀ D, 0 ≤ sieveDensity Ω D := fun D => prod_nonneg fun p _ => by positivity
  have hS : (#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ ∀ p ∈ ps, x % p ∉ Ω p} : ℝ) =
      ∑ x ∈ Ico n (n + N) with x ≡ r [MOD ℓ],
        (if ∀ p ∈ ps, x % p ∉ Ω p then 1 else 0 : ℝ) := by
    rw [sum_boole, filter_filter]
  have hcnt : ∀ D, sieveCount Ω ℓ r n N D = ∑ x ∈ Ico n (n + N) with x ≡ r [MOD ℓ],
      (if ∀ p ∈ D, x % p ∈ Ω p then 1 else 0 : ℝ) := by
    intro D
    rw [sieveCount, sum_boole, filter_filter]
  have hcount : ∀ D ∈ ps.powerset,
      |sieveCount Ω ℓ r n N D - N / ℓ * sieveDensity Ω D| ≤ sieveWeight Ω D := by
    intro D hD
    have hD := mem_powerset.1 hD
    exact abs_card_sieve_condition_sub_le Ω hℓ r n N D (fun p hp => hprime p (hD hp))
      (fun p hp => hcop p (hD hp)) (fun p hp => hΩ p (hD hp))
  have hT1 : ∑ D ∈ ps.powerset with #D ≤ K, (-1 : ℝ) ^ #D * sieveCount Ω ℓ r n N D =
      ∑ x ∈ Ico n (n + N) with x ≡ r [MOD ℓ], ∑ D ∈ ps.powerset with #D ≤ K,
        (-1 : ℝ) ^ #D * (if ∀ p ∈ D, x % p ∈ Ω p then 1 else 0 : ℝ) := by
    simp only [hcnt, mul_sum]
    exact sum_comm
  have hstep1 : |(#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ ∀ p ∈ ps, x % p ∉ Ω p} : ℝ) -
      ∑ D ∈ ps.powerset with #D ≤ K, (-1 : ℝ) ^ #D * sieveCount Ω ℓ r n N D| ≤
      ∑ D ∈ ps.powerset with #D = K + 1, sieveCount Ω ℓ r n N D := by
    rw [hS, hT1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x ∈ Ico n (n + N) with x ≡ r [MOD ℓ],
          |(if ∀ p ∈ ps, x % p ∉ Ω p then 1 else 0 : ℝ) - ∑ D ∈ ps.powerset with #D ≤ K,
            (-1 : ℝ) ^ #D * (if ∀ p ∈ D, x % p ∈ Ω p then 1 else 0 : ℝ)|
        ≤ ∑ x ∈ Ico n (n + N) with x ≡ r [MOD ℓ], ∑ D ∈ ps.powerset with #D = K + 1,
            (if ∀ p ∈ D, x % p ∈ Ω p then 1 else 0 : ℝ) :=
          sum_le_sum fun x _ => bonferroni_pointwise ps Ω K x
      _ = ∑ D ∈ ps.powerset with #D = K + 1, sieveCount Ω ℓ r n N D := by
          rw [sum_comm]
          exact sum_congr rfl fun D _ => (hcnt D).symm
  have hstep2 : |∑ D ∈ ps.powerset with #D ≤ K, (-1 : ℝ) ^ #D * sieveCount Ω ℓ r n N D -
      N / ℓ * ∑ D ∈ ps.powerset with #D ≤ K, (-1 : ℝ) ^ #D * sieveDensity Ω D| ≤
      ∑ D ∈ ps.powerset with #D ≤ K, sieveWeight Ω D := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hD => ?_)
    have h := hcount D (mem_filter.1 hD).1
    have e : (-1 : ℝ) ^ #D * sieveCount Ω ℓ r n N D - N / ℓ * ((-1 : ℝ) ^ #D * sieveDensity Ω D) =
        (-1 : ℝ) ^ #D * (sieveCount Ω ℓ r n N D - N / ℓ * sieveDensity Ω D) := by ring
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact h
  have hstep3 : ∑ D ∈ ps.powerset with #D = K + 1, sieveCount Ω ℓ r n N D ≤
      N / ℓ * ∑ D ∈ ps.powerset with #D = K + 1, sieveDensity Ω D +
        ∑ D ∈ ps.powerset with #D = K + 1, sieveWeight Ω D := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun D hD => ?_
    have h := hcount D (mem_filter.1 hD).1
    rw [abs_le] at h
    linarith
  have htail : ∑ D ∈ ps.powerset with ¬ #D ≤ K, sieveDensity Ω D ≤
      Real.exp (t * ∑ p ∈ ps, (#(Ω p) : ℝ) / p) / t ^ (K + 1) :=
    sum_prod_card_gt_le ps (fun p => (#(Ω p) : ℝ) / p) (fun p _ => by positivity) K ht
  have hstep4 : |∑ D ∈ ps.powerset with #D ≤ K, (-1 : ℝ) ^ #D * sieveDensity Ω D -
      ∏ p ∈ ps, (1 - (#(Ω p) : ℝ) / p)| ≤
      ∑ D ∈ ps.powerset with ¬ #D ≤ K, sieveDensity Ω D := by
    simp only [sieveDensity]
    rw [prod_one_sub_eq_sum, ← sum_filter_add_sum_filter_not ps.powerset (fun D => #D ≤ K)]
    rw [sub_add_cancel_left, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun D _ => ?_))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (prod_nonneg fun p _ => by positivity)]
  have hstep5 : ∑ D ∈ ps.powerset with #D = K + 1, sieveDensity Ω D ≤
      ∑ D ∈ ps.powerset with ¬ #D ≤ K, sieveDensity Ω D := by
    refine sum_le_sum_of_subset_of_nonneg (fun D hD => ?_) (fun D _ _ => hg0 D)
    obtain ⟨h1, h2⟩ := mem_filter.1 hD
    exact mem_filter.2 ⟨h1, by omega⟩
  have hstep6 : ∑ D ∈ ps.powerset with #D ≤ K, sieveWeight Ω D +
      ∑ D ∈ ps.powerset with #D = K + 1, sieveWeight Ω D =
      ∑ D ∈ ps.powerset with #D ≤ K + 1, ∏ p ∈ D, (#(Ω p) : ℝ) := by
    rw [← sum_filter_add_sum_filter_not {D ∈ ps.powerset | #D ≤ K + 1} (fun D => #D ≤ K)]
    congr 1
    · refine sum_congr ?_ fun _ _ => rfl
      ext D
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    · refine sum_congr ?_ fun _ _ => rfl
      ext D
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, by omega⟩
  have habs : |N / ℓ * ∑ D ∈ ps.powerset with #D ≤ K, (-1 : ℝ) ^ #D * sieveDensity Ω D -
      N / ℓ * ∏ p ∈ ps, (1 - (#(Ω p) : ℝ) / p)| ≤
      N / ℓ * ∑ D ∈ ps.powerset with ¬ #D ≤ K, sieveDensity Ω D := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left hstep4 hc0
  have hct := mul_le_mul_of_nonneg_left hstep5 hc0
  have hctail := mul_le_mul_of_nonneg_left htail hc0
  have hfin := abs_sub_le (#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ ∀ p ∈ ps, x % p ∉ Ω p} : ℝ)
    (∑ D ∈ ps.powerset with #D ≤ K, (-1 : ℝ) ^ #D * sieveCount Ω ℓ r n N D)
    (N / ℓ * ∏ p ∈ ps, (1 - (#(Ω p) : ℝ) / p))
  have hfin2 := abs_sub_le
    (∑ D ∈ ps.powerset with #D ≤ K, (-1 : ℝ) ^ #D * sieveCount Ω ℓ r n N D)
    (N / ℓ * ∑ D ∈ ps.powerset with #D ≤ K, (-1 : ℝ) ^ #D * sieveDensity Ω D)
    (N / ℓ * ∏ p ∈ ps, (1 - (#(Ω p) : ℝ) / p))
  linarith

theorem sum_prod_card_le_le (ps : Finset ℕ) (ω : ℕ → ℝ) (hω0 : ∀ p ∈ ps, 0 ≤ ω p)
    (hω : ∀ p ∈ ps, ω p ≤ 4) (K : ℕ) :
    ∑ D ∈ ps.powerset with #D ≤ K + 1, ∏ p ∈ D, ω p ≤
      (K + 2) * (4 * #ps + 1 : ℝ) ^ (K + 1) := by
  have h1 : ∀ D ∈ ps.powerset, ∏ p ∈ D, ω p ≤ (4 : ℝ) ^ #D := by
    intro D hD
    rw [← prod_const]
    exact prod_le_prod₀ (fun p hp => hω0 p (mem_powerset.1 hD hp))
      (fun p hp => hω p (mem_powerset.1 hD hp))
  have hX : (1 : ℝ) ≤ 4 * #ps + 1 := by
    have : (0 : ℝ) ≤ #ps := Nat.cast_nonneg _
    linarith
  calc ∑ D ∈ ps.powerset with #D ≤ K + 1, ∏ p ∈ D, ω p
      ≤ ∑ D ∈ ps.powerset with #D ≤ K + 1, (4 : ℝ) ^ #D :=
        sum_le_sum fun D hD => h1 D (mem_filter.1 hD).1
    _ = ∑ m ∈ range (K + 2), ((#ps).choose m : ℝ) * 4 ^ m := by
        rw [← sum_fiberwise_of_maps_to (g := card) (t := range (K + 2))
          (fun D hD => mem_range.2 (by have := (mem_filter.1 hD).2; omega))]
        refine sum_congr rfl fun m hm => ?_
        have hmK := mem_range.1 hm
        have e2 : {D ∈ {D ∈ ps.powerset | #D ≤ K + 1} | #D = m} = ps.powersetCard m := by
          ext D
          simp only [mem_filter, mem_powerset, mem_powersetCard]
          constructor
          · rintro ⟨⟨h1, _⟩, h2⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1, by omega⟩, h2⟩
        rw [e2, sum_congr rfl (fun D hD => by rw [(mem_powersetCard.1 hD).2]), sum_const,
          card_powersetCard, nsmul_eq_mul]
    _ ≤ ∑ m ∈ range (K + 2), (4 * #ps + 1 : ℝ) ^ (K + 1) := by
        refine sum_le_sum fun m hm => ?_
        have hmK : m ≤ K + 1 := Nat.lt_succ_iff.1 (mem_range.1 hm)
        have hc : ((#ps).choose m : ℝ) ≤ (#ps : ℝ) ^ m := by
          exact_mod_cast Nat.choose_le_pow (#ps) m
        calc ((#ps).choose m : ℝ) * 4 ^ m ≤ (#ps : ℝ) ^ m * 4 ^ m :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = (4 * #ps : ℝ) ^ m := by ring
          _ ≤ (4 * #ps + 1 : ℝ) ^ m := by
              gcongr
              linarith
          _ ≤ (4 * #ps + 1 : ℝ) ^ (K + 1) := pow_le_pow_right₀ hX hmK
    _ = (K + 2) * (4 * #ps + 1 : ℝ) ^ (K + 1) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

end B0101
