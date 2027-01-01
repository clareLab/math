module

public import B0199.Moment.Algebra.Conditions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0199.Moment.Algebra

open Filter Topology Finset

theorem polynomial_bound_base {c : ℝ} (hc : 1 < c) (h : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, (1 + (n : ℝ)) ^ h ≤ L * c ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt h hc).eventually (gt_mem_nhds zero_lt_one))
  have hc0 : 0 < c := by linarith
  refine ⟨((N : ℝ) + 1) ^ h * c + c, by positivity, fun n => ?_⟩
  by_cases hn : N ≤ n + 1
  · have u := (div_lt_iff₀ (by positivity : 0 < c ^ (n + 1))).mp (hN (n + 1) hn)
    rw [Nat.cast_add, Nat.cast_one, add_comm, pow_succ] at u
    have hcn : 1 ≤ c ^ n := one_le_pow₀ hc.le
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) h,
      mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) h) hc0.le]
  · have ht : 1 + (n : ℝ) ≤ (N : ℝ) + 1 := by
      have : n + 1 ≤ N := by omega
      have : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
      push_cast at this
      linarith
    have hcn : 1 ≤ c ^ n := one_le_pow₀ hc.le
    calc (1 + (n : ℝ)) ^ h ≤ ((N : ℝ) + 1) ^ h := pow_le_pow_left₀ (by positivity) ht _
      _ ≤ ((N : ℝ) + 1) ^ h * c := le_mul_of_one_le_right (by positivity) hc.le
      _ ≤ (((N : ℝ) + 1) ^ h * c + c) * 1 := by nlinarith
      _ ≤ _ := by gcongr

theorem small_square_real {f g : ℝ → ℝ} (hf : ∀ᶠ X in atTop, 0 ≤ f X)
    (hg : Tendsto g atTop (𝓝 0)) (h : ∀ᶠ X in atTop, f X ^ 2 ≤ g X) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => hf.mono fun X hX => ha.trans_le hX, fun ε hε => ?_⟩
  filter_upwards [hf, h, hg.eventually (gt_mem_nhds (pow_pos hε 2))] with X h0 hfX hgX
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hfX.trans_lt hgX)

theorem indicatorR_nonneg (P : Prop) : 0 ≤ indicatorR P := by
  unfold indicatorR
  split <;> norm_num

theorem indicatorR_sq (P : Prop) : indicatorR P ^ 2 = indicatorR P := by
  unfold indicatorR
  split <;> simp

theorem eventCount_eq {Ω : ℝ → Type} [∀ X, Fintype (Ω X)] (P : ∀ X, Ω X → Prop) (X : ℝ) :
    eventCount P X = ∑ x, indicatorR (P X x) := by
  classical
  unfold eventCount indicatorR
  rw [Finset.card_filter]
  push_cast
  rfl

theorem scaledRestrictedMoments : ScaledRestrictedMoments := by
  intro p hp Ω _ P G r b N h hN hP hb hex hm he
  obtain ⟨A, hA⟩ := hex
  obtain ⟨B, hB⟩ := hm
  obtain ⟨D, hD⟩ := he
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set c : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) - 1)) with hcdef
  have hc : 1 < c := Real.one_lt_rpow hp1 (by positivity)
  have hcr : ∀ n : ℕ, (p : ℝ) ^ ((n : ℝ) / ((p : ℝ) - 1)) = c ^ n := by
    intro n
    rw [hcdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  obtain ⟨L, hL, hl⟩ := polynomial_bound_base hc (2 * h)
  let f := fun X x => (1 + (r X x : ℝ)) ^ h
  have hf : ∀ X x, 0 ≤ f X x := fun X x => by positivity
  have good : Tendsto (fun X => (∑ x, f X x * indicatorR (G X x ∧ P X x)) / N X) atTop
      (𝓝 0) := by
    have hu : Tendsto (fun X => (L * D) * (eventCount P X / N X)) atTop (𝓝 0) := by
      simpa using hP.const_mul (L * D)
    refine small_square_real ?_ hu ?_
    · filter_upwards [hN] with X hX
      exact div_nonneg (sum_nonneg fun x _ => mul_nonneg (hf X x) (indicatorR_nonneg _)) hX.le
    · filter_upwards [hN, hD] with X hNX hDX
      have hcs := sum_mul_sq_le_sq_mul_sq univ (fun x => f X x * indicatorR (G X x ∧ P X x))
        (fun x => indicatorR (P X x))
      have e1 : ∀ x, f X x * indicatorR (G X x ∧ P X x) * indicatorR (P X x) =
          f X x * indicatorR (G X x ∧ P X x) := by
        intro x
        by_cases hx : P X x <;> simp [indicatorR, hx]
      simp only [e1, indicatorR_sq, mul_pow] at hcs
      have e2 : ∑ x, f X x ^ 2 * indicatorR (G X x ∧ P X x) ≤
          L * ∑ x, (p : ℝ) ^ ((r X x : ℝ) / ((p : ℝ) - 1)) * indicatorR (G X x ∧ P X x) := by
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [hcr, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (indicatorR_nonneg _)
        simp only [f, ← pow_mul, mul_comm h 2]
        exact hl _
      rw [div_pow, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hNX] at hDX
      rw [eventCount_eq]
      have hcnt : 0 ≤ ∑ x, indicatorR (P X x) := sum_nonneg fun x _ => indicatorR_nonneg _
      calc (∑ x, f X x * indicatorR (G X x ∧ P X x)) ^ 2
          ≤ (∑ x, f X x ^ 2 * indicatorR (G X x ∧ P X x)) * ∑ x, indicatorR (P X x) := hcs
        _ ≤ (L * (D * N X)) * ∑ x, indicatorR (P X x) := by
          gcongr
          exact e2.trans (mul_le_mul_of_nonneg_left hDX hL)
        _ = L * D * ((∑ x, indicatorR (P X x)) / N X) * N X ^ 2 := by
          field_simp
  have bad : Tendsto (fun X => (∑ x, f X x * indicatorR (¬ G X x)) / N X) atTop (𝓝 0) := by
    have ht : Tendsto (fun X => |B| * 4 ^ h * |A| / b X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hb
    refine small_square_real ?_ ht ?_
    · filter_upwards [hN] with X hX
      exact div_nonneg (sum_nonneg fun x _ => mul_nonneg (hf X x) (indicatorR_nonneg _)) hX.le
    · filter_upwards [hN, hA, hB, hb.eventually (eventually_ge_atTop (1 : ℝ))] with X hNX ha hm' bx
      have hcs := sum_mul_sq_le_sq_mul_sq univ (f X) (fun x => indicatorR (¬ G X x))
      simp only [indicatorR_sq, f, ← pow_mul, mul_comm h 2] at hcs
      have hb0 : 0 < b X := by linarith
      have hcnt := eventCount_eq (fun X x => ¬ G X x) X
      have h1 : (∑ x, (1 + (r X x : ℝ)) ^ (2 * h)) / N X ≤ |B| * (4 * b X ^ 2) ^ h := by
        refine hm'.trans ?_
        rw [pow_mul]
        have : (1 + b X) ^ 2 ≤ 4 * b X ^ 2 := by nlinarith
        calc B * ((1 + b X) ^ 2) ^ h ≤ |B| * ((1 + b X) ^ 2) ^ h :=
              mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
          _ ≤ |B| * (4 * b X ^ 2) ^ h := by gcongr
      have h2 : eventCount (fun X x => ¬ G X x) X / N X ≤ |A| / b X ^ (2 * h + 1) := by
        rw [le_div_iff₀ (by positivity)]
        exact ha.trans (le_abs_self A)
      rw [div_pow]
      have hN2 : (0 : ℝ) < N X ^ 2 := by positivity
      rw [div_le_iff₀ hN2]
      calc (∑ x, (1 + (r X x : ℝ)) ^ h * indicatorR (¬ G X x)) ^ 2
          ≤ (∑ x, (1 + (r X x : ℝ)) ^ (2 * h)) * ∑ x, indicatorR (¬ G X x) := hcs
        _ = ((∑ x, (1 + (r X x : ℝ)) ^ (2 * h)) / N X) *
            (eventCount (fun X x => ¬ G X x) X / N X) * N X ^ 2 := by
          rw [hcnt]
          field_simp
        _ ≤ (|B| * (4 * b X ^ 2) ^ h) * (|A| / b X ^ (2 * h + 1)) * N X ^ 2 := by
          have hS : 0 ≤ (∑ x, (1 + (r X x : ℝ)) ^ (2 * h)) / N X :=
            div_nonneg (sum_nonneg fun x _ => by positivity) hNX.le
          have hE : 0 ≤ eventCount (fun X x => ¬ G X x) X / N X :=
            div_nonneg (by unfold eventCount; positivity) hNX.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 hE (le_trans hS h1)) (sq_nonneg _)
        _ = |B| * 4 ^ h * |A| / b X * N X ^ 2 := by
          rw [mul_pow, ← pow_mul, pow_succ]
          field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa using good.add bad) ?_ ?_
  · filter_upwards [hN] with X hX
    exact div_nonneg (sum_nonneg fun x _ => mul_nonneg (by positivity) (indicatorR_nonneg _))
      hX.le
  · filter_upwards [hN] with X hX
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hX.le
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases hG : G X x <;> by_cases hPx : P X x <;> simp [indicatorR, hG, hPx, f]; positivity

end B0199.Moment.Algebra
