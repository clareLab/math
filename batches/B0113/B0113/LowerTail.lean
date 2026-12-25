module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace B0113

open Finset

noncomputable def lowerTail (ℓ v : ℕ) : ℝ :=
  (∑ i ∈ (range v).filter fun i => 4 * i ≤ ℓ, (ℓ.choose i : ℝ)) / 2 ^ ℓ

theorem lowerTail_nonneg (ℓ v : ℕ) : 0 ≤ lowerTail ℓ v := by
  unfold lowerTail
  positivity

theorem tail_weight_ge_one {ℓ i : ℕ} (hi : 4 * i ≤ ℓ) :
    (1 : ℝ) ≤ (5 / 4) ^ ℓ * (256 / 625) ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  have e : (5 / 4 : ℝ) ^ 4 * (256 / 625) = 1 := by norm_num
  calc (1 : ℝ) ≤ (5 / 4) ^ d := one_le_pow₀ (by norm_num)
    _ = (5 / 4) ^ d * ((5 / 4) ^ 4 * (256 / 625)) ^ i := by rw [e, one_pow, mul_one]
    _ = (5 / 4) ^ (4 * i + d) * (256 / 625) ^ i := by rw [pow_add, pow_mul, mul_pow]; ring

theorem lowerTail_le_pow (ℓ v : ℕ) : lowerTail ℓ v ≤ (881 / 1000) ^ ℓ := by
  unfold lowerTail
  have hsum : ∑ i ∈ (range v).filter (fun i => 4 * i ≤ ℓ), (ℓ.choose i : ℝ) ≤
      (881 / 500) ^ ℓ := by
    calc ∑ i ∈ (range v).filter (fun i => 4 * i ≤ ℓ), (ℓ.choose i : ℝ)
        ≤ ∑ i ∈ (range v).filter (fun i => 4 * i ≤ ℓ),
            (ℓ.choose i : ℝ) * ((5 / 4) ^ ℓ * (256 / 625) ^ i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := tail_weight_ge_one (mem_filter.mp hi).2
          have h0 : (0 : ℝ) ≤ ℓ.choose i := Nat.cast_nonneg _
          nlinarith
      _ ≤ ∑ i ∈ range (ℓ + 1), (ℓ.choose i : ℝ) * ((5 / 4) ^ ℓ * (256 / 625) ^ i) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
          intro i hi
          rw [mem_filter] at hi
          rw [mem_range]
          omega
      _ = (5 / 4) ^ ℓ * (256 / 625 + 1) ^ ℓ := by
          rw [add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [one_pow, mul_one]
          ring
      _ = (881 / 500) ^ ℓ := by rw [← mul_pow]; norm_num
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (881 / 500 : ℝ) ^ ℓ := hsum
    _ = (881 / 1000) ^ ℓ * 2 ^ ℓ := by rw [← mul_pow]; norm_num

theorem lowerTail_le_of_le {ℓ t : ℕ} (hℓ : 64 * t ≤ ℓ) (v : ℕ) :
    lowerTail ℓ v ≤ ((1 : ℝ) / 256) ^ t := by
  have h1 : (881 / 1000 : ℝ) ^ ℓ ≤ (881 / 1000) ^ (64 * t) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓ
  have h2 : (881 / 1000 : ℝ) ^ 64 ≤ 1 / 256 := by norm_num
  calc lowerTail ℓ v ≤ (881 / 1000) ^ ℓ := lowerTail_le_pow ℓ v
    _ ≤ (881 / 1000) ^ (64 * t) := h1
    _ = ((881 / 1000) ^ 64) ^ t := by rw [pow_mul]
    _ ≤ (1 / 256) ^ t := pow_le_pow_left₀ (by positivity) h2 t

theorem sum_choose_add_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (v : ℕ) :
    ∑ i ∈ range v, ℓ.choose i + 1 ≤ (1 + ℓ) ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ]
    have h1 : ℓ.choose v ≤ ℓ ^ v := Nat.choose_le_pow ℓ v
    have h2 : ℓ ^ v ≤ (1 + ℓ) ^ v := Nat.pow_le_pow_left (by omega) v
    have h3 : (1 + ℓ) ^ v ≤ ℓ * (1 + ℓ) ^ v := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : (1 + ℓ) ^ (v + 1) = (1 + ℓ) ^ v + ℓ * (1 + ℓ) ^ v := by ring
    omega

theorem lowerTail_le_pow_sub {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (v : ℕ) :
    lowerTail ℓ v ≤ (((1 : ℝ) + ℓ) ^ v - 1) / 2 ^ ℓ := by
  unfold lowerTail
  gcongr
  calc ∑ i ∈ (range v).filter (fun i => 4 * i ≤ ℓ), (ℓ.choose i : ℝ)
      ≤ ∑ i ∈ range v, (ℓ.choose i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity
    _ ≤ ((1 : ℝ) + ℓ) ^ v - 1 := by
        have := sum_choose_add_one_le hℓ v
        have h' : ((∑ i ∈ range v, ℓ.choose i + 1 : ℕ) : ℝ) ≤ ((1 + ℓ) ^ v : ℕ) := by
          exact_mod_cast this
        push_cast at h'
        linarith

theorem one_add_pow_sub_one_le {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    (1 + y) ^ n - 1 ≤ n * y * (1 + y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (1 + y) ^ (n + 1) := one_le_pow₀ (by linarith)
    have h2 : (0 : ℝ) ≤ (1 + y) ^ n := by positivity
    have e : (1 + y) ^ (n + 1) - 1 = (1 + y) * ((1 + y) ^ n - 1) + y := by ring
    rw [e]
    push_cast
    have h3 : (1 + y) * ((1 + y) ^ n - 1) ≤ (1 + y) * (n * y * (1 + y) ^ n) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h4 : y ≤ y * (1 + y) ^ (n + 1) := by nlinarith
    calc (1 + y) * ((1 + y) ^ n - 1) + y ≤
          (1 + y) * (n * y * (1 + y) ^ n) + y * (1 + y) ^ (n + 1) :=
          add_le_add h3 h4
      _ = (n + 1) * y * (1 + y) ^ (n + 1) := by ring

theorem one_add_pow_sub_one_le_three {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : n * y ≤ 1) :
    (1 + y) ^ n - 1 ≤ 3 * (n * y) := by
  have h1 : (1 + y) ^ n ≤ Real.exp (n * y) := by
    calc (1 + y) ^ n ≤ Real.exp y ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) n
      _ = Real.exp (n * y) := by rw [← Real.exp_nat_mul]
  have h2 : Real.exp (n * y) ≤ Real.exp 1 := Real.exp_le_exp.mpr hn
  have h3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have h4 := one_add_pow_sub_one_le hy n
  have h5 : (0 : ℝ) ≤ n * y := by positivity
  nlinarith

theorem card_few_disagreements_le {α : Type} [Fintype α] [DecidableEq α] (T : Finset α)
    (c : α → Bool) (v : ℕ) :
    (univ.filter fun F : α → Bool => (T.filter fun a => F a ≠ c a).card < v).card ≤
      (∑ i ∈ range v, T.card.choose i) * 2 ^ (Fintype.card α - T.card) := by
  let Φ : (α → Bool) → Finset α × ({a // a ∉ T} → Bool) :=
    fun F => (T.filter fun a => F a ≠ c a, fun a => F a.1)
  have hD : (T.powerset.filter fun D => D.card < v).card ≤ ∑ i ∈ range v, T.card.choose i := by
    calc (T.powerset.filter fun D => D.card < v).card
        ≤ ((range v).biUnion fun i => T.powersetCard i).card := by
          refine card_le_card fun D hD => ?_
          rw [mem_filter, mem_powerset] at hD
          rw [mem_biUnion]
          exact ⟨D.card, mem_range.mpr hD.2, mem_powersetCard.mpr ⟨hD.1, rfl⟩⟩
      _ ≤ ∑ i ∈ range v, (T.powersetCard i).card := card_biUnion_le
      _ = ∑ i ∈ range v, T.card.choose i := by
          refine Finset.sum_congr rfl fun i _ => card_powersetCard _ _
  have hcomp : Fintype.card {a // a ∉ T} = Fintype.card α - T.card := by
    rw [Fintype.card_subtype]
    have e : (univ.filter fun a => a ∉ T) = Tᶜ := by
      ext a
      simp
    rw [e, card_compl]
  calc _ ≤ ((T.powerset.filter fun D => D.card < v) ×ˢ
        (univ : Finset ({a // a ∉ T} → Bool))).card := by
        refine card_le_card_of_injOn Φ ?_ ?_
        · intro F hF
          rw [coe_filter] at hF
          simp only [mem_univ, true_and, Set.mem_ofPred_eq] at hF
          rw [mem_coe, mem_product, mem_filter, mem_powerset]
          exact ⟨⟨filter_subset _ _, hF⟩, mem_univ _⟩
        · intro F _ F' _ he
          simp only [Φ, Prod.mk.injEq] at he
          funext a
          by_cases ha : a ∈ T
          · have h1 : (a ∈ T.filter fun a => F a ≠ c a) ↔ (a ∈ T.filter fun a => F' a ≠ c a) := by
              rw [he.1]
            simp only [mem_filter, ha, true_and] at h1
            cases hFa : F a <;> cases hF'a : F' a <;> cases hca : c a <;> simp_all
          · exact congrFun he.2 ⟨a, ha⟩
    _ = (T.powerset.filter fun D => D.card < v).card * 2 ^ (Fintype.card α - T.card) := by
        rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, hcomp]
    _ ≤ _ := Nat.mul_le_mul_right _ hD

theorem card_few_disagreements_le_lowerTail {α : Type} [Fintype α] [DecidableEq α]
    (T : Finset α) (c : α → Bool) {v : ℕ} (hv : 4 * v ≤ T.card) :
    ((univ.filter fun F : α → Bool => (T.filter fun a => F a ≠ c a).card < v).card : ℝ) ≤
      lowerTail T.card v * 2 ^ Fintype.card α := by
  have h1 := card_few_disagreements_le T c v
  have hfilt : (range v).filter (fun i => 4 * i ≤ T.card) = range v := by
    refine filter_true_of_mem fun i hi => ?_
    rw [mem_range] at hi
    omega
  have hT : T.card ≤ Fintype.card α := card_le_univ T
  unfold lowerTail
  rw [hfilt]
  have h2 : (2 : ℝ) ^ Fintype.card α = 2 ^ T.card * 2 ^ (Fintype.card α - T.card) := by
    rw [← pow_add, Nat.add_sub_cancel' hT]
  have h3 : (0 : ℝ) < 2 ^ T.card := by positivity
  calc _ ≤ (((∑ i ∈ range v, T.card.choose i) * 2 ^ (Fintype.card α - T.card) : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = (∑ i ∈ range v, (T.card.choose i : ℝ)) * 2 ^ (Fintype.card α - T.card) := by
        push_cast
        ring
    _ = (∑ i ∈ range v, (T.card.choose i : ℝ)) / 2 ^ T.card * 2 ^ Fintype.card α := by
        rw [h2]
        field_simp

end B0113
