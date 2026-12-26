module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0135

open Finset

theorem card_filter_powerset_le_exp {ι : Type*} (s : Finset ι) {κ : ℝ} (h0 : 0 < κ)
    (h1 : κ ≤ 1 / 2) :
    ((s.powerset.filter fun t => (t.card : ℝ) ≤ κ * s.card).card : ℝ) ≤
      Real.exp (s.card * Real.binEntropy κ) := by
  have hκ1 : 0 < 1 - κ := by linarith
  have hlog : Real.log κ ≤ Real.log (1 - κ) := Real.log_le_log h0 (by linarith)
  have hsum : ∑ t ∈ s.powerset, κ ^ t.card * (1 - κ) ^ (s.card - t.card) = 1 := by
    rw [Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]
  have hterm : ∀ t ∈ s.powerset.filter (fun t => (t.card : ℝ) ≤ κ * s.card),
      Real.exp (-(s.card * Real.binEntropy κ)) ≤ κ ^ t.card * (1 - κ) ^ (s.card - t.card) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_powerset] at ht
    have hts : t.card ≤ s.card := Finset.card_le_card ht.1
    have e1 : κ ^ t.card = Real.exp (t.card * Real.log κ) := by
      rw [Real.exp_nat_mul, Real.exp_log h0]
    have e2 : (1 - κ) ^ (s.card - t.card) =
        Real.exp (((s.card - t.card : ℕ) : ℝ) * Real.log (1 - κ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hκ1]
    rw [e1, e2, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hts]
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hlog)]
  have hle : ((s.powerset.filter fun t => (t.card : ℝ) ≤ κ * s.card).card : ℝ) *
      Real.exp (-(s.card * Real.binEntropy κ)) ≤ 1 := by
    calc ((s.powerset.filter fun t => (t.card : ℝ) ≤ κ * s.card).card : ℝ) *
          Real.exp (-(s.card * Real.binEntropy κ))
        = ∑ t ∈ s.powerset.filter (fun t => (t.card : ℝ) ≤ κ * s.card),
            Real.exp (-(s.card * Real.binEntropy κ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ s.powerset.filter (fun t => (t.card : ℝ) ≤ κ * s.card),
            κ ^ t.card * (1 - κ) ^ (s.card - t.card) := Finset.sum_le_sum hterm
      _ ≤ ∑ t ∈ s.powerset, κ ^ t.card * (1 - κ) ^ (s.card - t.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun t _ _ => mul_nonneg (pow_nonneg h0.le _) (pow_nonneg hκ1.le _))
      _ = 1 := hsum
  calc ((s.powerset.filter fun t => (t.card : ℝ) ≤ κ * s.card).card : ℝ)
      = ((s.powerset.filter fun t => (t.card : ℝ) ≤ κ * s.card).card : ℝ) *
          Real.exp (-(s.card * Real.binEntropy κ)) * Real.exp (s.card * Real.binEntropy κ) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (s.card * Real.binEntropy κ) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = Real.exp (s.card * Real.binEntropy κ) := one_mul _

theorem ncard_univ_pi {ι β : Type*} [Fintype ι] [Finite β] (S : ι → Set β) :
    (Set.pi Set.univ S).ncard = ∏ i, (S i).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi S), Nat.card_pi]
  simp only [Nat.card_coe_set_eq]

theorem pow_ncard_le_ncard_image {O Y Y' : Type*} [Fintype O] [Finite Y] (Q : Y → Y')
    (S₀ : Set Y) (T : Set (O → Y)) (hT : ∀ Ψ : O → Y, (∀ o, Ψ o ∈ S₀) → Ψ ∈ T) :
    (Q '' S₀).ncard ^ Fintype.card O ≤ ((fun Ψ : O → Y => Q ∘ Ψ) '' T).ncard := by
  have hsub : Set.pi Set.univ (fun _ : O => Q '' S₀) ⊆ (fun Ψ : O → Y => Q ∘ Ψ) '' T := by
    intro ζ hζ
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_image] at hζ
    choose Ψ hΨ hQ using hζ
    exact ⟨Ψ, hT Ψ hΨ, funext hQ⟩
  have hfin : ((fun Ψ : O → Y => Q ∘ Ψ) '' T).Finite := (Set.toFinite T).image _
  have hfin' : (Q '' S₀).Finite := (Set.toFinite S₀).image _
  calc (Q '' S₀).ncard ^ Fintype.card O = ∏ _o : O, (Q '' S₀).ncard := by
        rw [Finset.prod_const, Finset.card_univ]
    _ = (Set.pi Set.univ (fun _ : O => Q '' S₀)).ncard := by
        rw [← Nat.card_coe_set_eq (Set.pi Set.univ (fun _ : O => Q '' S₀)),
          Nat.card_congr (Equiv.Set.univPi _), Nat.card_pi]
        simp only [Nat.card_coe_set_eq]
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

open Classical in
theorem ncard_image_le_of_few_bad {O Y Y' : Type*} [Fintype O] [Finite Y] (Q : Y → Y')
    (good : Set Y) {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 2) (T : Set (O → Y))
    (hT : ∀ Ψ ∈ T, ((Finset.univ.filter fun o => Ψ o ∉ good).card : ℝ) ≤
      κ * Fintype.card O) :
    (((fun Ψ : O → Y => Q ∘ Ψ) '' T).ncard : ℝ) ≤
      Real.exp (Fintype.card O * Real.binEntropy κ) * ((Q '' good).ncard : ℝ) ^ Fintype.card O *
        (Nat.card Y : ℝ) ^ (κ * Fintype.card O) := by
  classical
  set m := Fintype.card O
  set small := (Finset.univ : Finset O).powerset.filter
    (fun B => (B.card : ℝ) ≤ κ * m)
  set P : Finset O → Set (O → Y') :=
    fun B => Set.pi Set.univ (fun o => if o ∈ B then Set.range Q else Q '' good)
  have hsub : (fun Ψ : O → Y => Q ∘ Ψ) '' T ⊆ ⋃ B ∈ small, P B := by
    rintro _ ⟨Ψ, hΨ, rfl⟩
    simp only [Set.mem_iUnion]
    refine ⟨Finset.univ.filter fun o => Ψ o ∉ good, ?_, ?_⟩
    · simp only [small, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact hT Ψ hΨ
    · simp only [P, Set.mem_pi, Set.mem_univ, true_implies]
      intro o
      split_ifs with ho
      · exact ⟨Ψ o, rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ho
        exact ⟨Ψ o, ho, rfl⟩
  have hfinY : ∀ B, (P B).Finite := fun B => by
    refine Set.Finite.pi (fun o => ?_)
    split_ifs
    · exact Set.finite_range Q
    · exact (Set.toFinite good).image Q
  have hrange : (Set.range Q).ncard ≤ Nat.card Y := by
    rw [← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le (Set.toFinite _)
  have hm1 : ∀ B ∈ small, (B.card : ℝ) ≤ κ * m := fun B hB => (Finset.mem_filter.1 hB).2
  have hcard : ∀ B ∈ small, ((P B).ncard : ℝ) ≤
      ((Q '' good).ncard : ℝ) ^ m * (Nat.card Y : ℝ) ^ (κ * m) := by
    intro B hB
    have hBm : (B.card : ℝ) ≤ κ * m := hm1 B hB
    have hBc : B.card ≤ m := Finset.card_le_univ B
    have hPB : (P B).ncard = (Set.range Q).ncard ^ B.card * (Q '' good).ncard ^ (m - B.card) := by
      have : (P B).ncard = ∏ o, (if o ∈ B then (Set.range Q).ncard else (Q '' good).ncard) := by
        rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi _), Nat.card_pi]
        refine Finset.prod_congr rfl fun o _ => ?_
        split_ifs <;> simp only [Nat.card_coe_set_eq]
      rw [this, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hc1 : (Finset.univ.filter fun o => o ∈ B).card = B.card := by simp
      have hc2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun o => o ∈ B)
      rw [Finset.card_univ] at hc2
      have hc3 : (Finset.univ.filter fun o => ¬ o ∈ B).card = m - B.card := by omega
      rw [hc1, hc3]
    rw [hPB]
    push_cast
    rcases Nat.eq_zero_or_pos (Q '' good).ncard with hg | hg
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · have : B.card = 0 := by omega
        simp [hm, this]
      · have hlt : B.card < m := by
          have : (B.card : ℝ) < m := lt_of_le_of_lt hBm (by
            have : (0 : ℝ) < m := by exact_mod_cast hm
            nlinarith)
          exact_mod_cast this
        have h0g : ((Q '' good).ncard : ℝ) ^ (m - B.card) = 0 := by
          rw [hg, Nat.cast_zero, zero_pow (by omega)]
        rw [h0g, mul_zero]
        positivity
    · obtain ⟨_, y, -, -⟩ := Set.nonempty_of_ncard_ne_zero (s := Q '' good) (by omega)
      have hY : 1 ≤ Nat.card Y :=
        Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨y⟩, inferInstance⟩)
      have hg1 : (1 : ℝ) ≤ (Q '' good).ncard := by exact_mod_cast hg
      have hY1 : (1 : ℝ) ≤ Nat.card Y := by exact_mod_cast hY
      calc ((Set.range Q).ncard : ℝ) ^ B.card * ((Q '' good).ncard : ℝ) ^ (m - B.card)
          ≤ (Nat.card Y : ℝ) ^ B.card * ((Q '' good).ncard : ℝ) ^ m := by
            exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrange) _)
              (pow_le_pow_right₀ hg1 (Nat.sub_le _ _)) (by positivity) (by positivity)
        _ = ((Q '' good).ncard : ℝ) ^ m * (Nat.card Y : ℝ) ^ ((B.card : ℕ) : ℝ) := by
            rw [Real.rpow_natCast, mul_comm]
        _ ≤ ((Q '' good).ncard : ℝ) ^ m * (Nat.card Y : ℝ) ^ (κ * m) := by
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 hBm)
              (by positivity)
  calc (((fun Ψ : O → Y => Q ∘ Ψ) '' T).ncard : ℝ)
      ≤ ((⋃ B ∈ small, P B).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub (Set.Finite.biUnion small.finite_toSet
          (fun B _ => hfinY B))
    _ ≤ ∑ B ∈ small, ((P B).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le small P
    _ ≤ ∑ _B ∈ small, ((Q '' good).ncard : ℝ) ^ m * (Nat.card Y : ℝ) ^ (κ * m) :=
        Finset.sum_le_sum hcard
    _ = (small.card : ℝ) * (((Q '' good).ncard : ℝ) ^ m * (Nat.card Y : ℝ) ^ (κ * m)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (m * Real.binEntropy κ) *
          (((Q '' good).ncard : ℝ) ^ m * (Nat.card Y : ℝ) ^ (κ * m)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := card_filter_powerset_le_exp (Finset.univ : Finset O) h0 h1
        rw [Finset.card_univ] at this
        exact this
    _ = _ := by ring

end B0135
