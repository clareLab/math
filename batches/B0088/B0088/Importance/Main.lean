module

public import B0088.Importance.Walk
public import B0088.Importance.Bias
public import B0088.Statements.Main
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace B0088

open Finset
open scoped InnerProductSpace

theorem total_importance_le_of_antitone {G : Type} [Group G] [Fintype G]
    {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    {H : Fin m → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (π : ∀ i, G →* H i ≃ₗᵢ[ℂ] H i) (v : ∀ i, H i)
    (hsort : ∀ i j, i ≤ j →
      ‖π j (s j) (v j) - v j‖ ^ 2 / (∑ l, w l * ‖π j (s l) (v j) - v j‖ ^ 2) ≤
        ‖π i (s i) (v i) - v i‖ ^ 2 / (∑ l, w l * ‖π i (s l) (v i) - v i‖ ^ 2)) :
    ∑ i, w i * ‖π i (s i) (v i) - v i‖ ^ 2 / (∑ j, w j * ‖π i (s j) (v i) - v i‖ ^ 2) ≤
      256 * Real.log (Fintype.card G) := by
  classical
  set E : Fin m → ℝ := fun i => ∑ j, w j * ‖π i (s j) (v i) - v i‖ ^ 2
  set a : Fin m → ℝ := fun i => w i * ‖π i (s i) (v i) - v i‖ ^ 2 / E i with ha
  set p : Fin m → ℝ := fun i => a i / 16 with hp
  have hE0 : ∀ i, 0 ≤ E i := fun i => sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have hwE : ∀ i, w i * ‖π i (s i) (v i) - v i‖ ^ 2 ≤ E i := fun i =>
    single_le_sum (f := fun j => w j * ‖π i (s j) (v i) - v i‖ ^ 2)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (mem_univ i)
  have ha0 : ∀ i, 0 ≤ a i := fun i => div_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (hE0 i)
  have ha1 : ∀ i, a i ≤ 1 := fun i => div_le_one_of_le₀ (hwE i) (hE0 i)
  have hp01 : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => ⟨by simp only [hp]; linarith [ha0 i],
    by simp only [hp]; linarith [ha1 i]⟩
  set W : (Fin m → Bool × Bool) → ℝ := fun x => ∏ j, stepWeight (p j) (x j)
  have hW0 : ∀ x, 0 ≤ W x := fun x => prod_nonneg fun j _ =>
    stepWeight_nonneg (hp01 j).1 (hp01 j).2 _
  have hW1 : ∑ x, W x = 1 := by
    have h := walkMean_const p (1 : ℝ)
    simp only [walkMean, uniformMean_const, smul_eq_mul, mul_one] at h
    exact h
  set Y : Fin m → (Fin m → Bool × Bool) → (Fin m → Bool) → ℝ := fun k =>
    stepSignCorrelation (π k) (v k) s k with hY
  set Q : Fin m → ℝ := fun k => ∑ x, W x * (uniformMean (Y k x)) ^ 2 with hQ
  have hQ0 : ∀ k, 0 ≤ Q k := fun k => sum_nonneg fun x _ => mul_nonneg (hW0 x) (sq_nonneg _)
  have hA : ∀ k, p k / 4 ≤ Q k := by
    intro k
    by_cases hpk : p k = 0
    · rw [hpk, zero_div]
      exact hQ0 k
    have hak : 0 < a k := by
      have : a k ≠ 0 := fun h => hpk (by simp only [hp, h, zero_div])
      exact lt_of_le_of_ne (ha0 k) (Ne.symm this)
    have hEk : 0 < E k := by
      rcases eq_or_lt_of_le (hE0 k) with h | h
      · exfalso
        have : a k = 0 := by simp only [ha, ← h, div_zero]
        linarith
      · exact h
    have hdk : 0 < ‖π k (s k) (v k) - v k‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (π k (s k) (v k) - v k)) with h | h
      · exfalso
        have : a k = 0 := by simp only [ha, ← h]; ring
        linarith
      · exact h
    have hcond : (∑ j, if k < j then p j * ‖π k (s j) (v k) - v k‖ ^ 2 else 0) ≤
        ‖π k (s k) (v k) - v k‖ ^ 2 / 16 := by
      set rk := ‖π k (s k) (v k) - v k‖ ^ 2 / E k with hrk
      have hrk0 : 0 ≤ rk := div_nonneg (sq_nonneg _) (hE0 k)
      have hterm : ∀ j, (if k < j then p j * ‖π k (s j) (v k) - v k‖ ^ 2 else 0) ≤
          rk / 16 * (w j * ‖π k (s j) (v k) - v k‖ ^ 2) := by
        intro j
        have hnn : 0 ≤ rk / 16 * (w j * ‖π k (s j) (v k) - v k‖ ^ 2) :=
          mul_nonneg (by positivity) (mul_nonneg (hw j) (sq_nonneg _))
        split_ifs with hkj
        · have hs := hsort k j hkj.le
          have hpj : p j = w j * (‖π j (s j) (v j) - v j‖ ^ 2 / E j) / 16 := by
            simp only [hp, ha]
            ring
          rw [hpj]
          have h1 : w j * (‖π j (s j) (v j) - v j‖ ^ 2 / E j) ≤ w j * rk :=
            mul_le_mul_of_nonneg_left hs (hw j)
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖π k (s j) (v k) - v k‖)
          nlinarith
        · exact hnn
      refine (sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_)
      rw [← mul_sum]
      change rk / 16 * E k = _
      have hEk' := hEk.ne'
      rw [hrk]
      field_simp
    have hadv := walkMean_stepSignCorrelation_ge m p hp01 s (π k) (v k) k hdk hcond
    have hle : walkMean p (Y k) ≤ p k / 4 + Q k := by
      have hpt : ∀ x, uniformMean (Y k x) ≤
          (bif (x k).1 then (1 : ℝ) else 0) / 4 + (uniformMean (Y k x)) ^ 2 := by
        intro x
        rcases Bool.eq_false_or_eq_true (x k).1 with h | h
        · simp only [h, Bool.cond_true]
          nlinarith [sq_nonneg (uniformMean (Y k x) - 1 / 2)]
        · have hz : Y k x = fun _ => 0 := by
            funext b
            simp only [hY, stepSignCorrelation, h, Bool.cond_false, zero_mul]
          rw [hz, uniformMean_const]
          simp [h]
      have hind : ∑ x, W x * (bif (x k).1 then (1 : ℝ) else 0) = p k := by
        have h := walkMean_indicator m p k
        simp only [walkMean, uniformMean_const, smul_eq_mul] at h
        exact h
      calc walkMean p (Y k) = ∑ x, W x * uniformMean (Y k x) := rfl
        _ ≤ ∑ x, W x * ((bif (x k).1 then (1 : ℝ) else 0) / 4 + (uniformMean (Y k x)) ^ 2) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hW0 x)
        _ = (∑ x, W x * (bif (x k).1 then (1 : ℝ) else 0)) / 4 +
            ∑ x, W x * (uniformMean (Y k x)) ^ 2 := by
            rw [sum_div, ← sum_add_distrib]
            exact sum_congr rfl fun x _ => by ring
        _ = p k / 4 + Q k := by simp only [hind, hQ]
    linarith
  have hB : ∑ k, Q k ≤ 4 * Real.log (Fintype.card G) := by
    have hbias : ∀ x, ∑ k, (uniformMean (Y k x)) ^ 2 ≤ 4 * Real.log (Fintype.card G) := by
      intro x
      have h := sum_sq_bias_le_log_card m (fun b => walk m s x b)
        (fun k b g => (bif (x k).1 then (1 : ℝ) else 0) * nearestSign (π k) (v k) (s k) (x k).2
          (π k ((prefixWalk m s x b k)⁻¹ * g) (v k)))
        (fun k b g => by
          rcases Bool.eq_false_or_eq_true (x k).1 with h | h
          · simp only [h, Bool.cond_true, one_mul]
            unfold nearestSign
            split_ifs <;> norm_num
          · simp only [h, Bool.cond_false, zero_mul, abs_zero]
            norm_num)
        (fun k b b' hb => by
          funext g
          rw [prefixWalk_congr m s x b b' k hb])
      refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) h
      congr 2
      funext b
      have e : (prefixWalk m s x b k)⁻¹ * walk m s x b =
          stepElement (s k) (x k) (b k) * suffixWalk m s x b k := by
        rw [walk_eq_prefixWalk_mul m s x b k, mul_assoc, inv_mul_cancel_left]
      simp only [hY, stepSignCorrelation, e]
      ring
    calc ∑ k, Q k = ∑ x, W x * ∑ k, (uniformMean (Y k x)) ^ 2 := by
          simp only [hQ, mul_sum]
          exact sum_comm
      _ ≤ ∑ x, W x * (4 * Real.log (Fintype.card G)) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hbias x) (hW0 x)
      _ = 4 * Real.log (Fintype.card G) := by rw [← sum_mul, hW1, one_mul]
  have h1 : ∑ k, p k / 4 ≤ ∑ k, Q k := sum_le_sum fun k _ => hA k
  have h2 : ∑ k, p k / 4 = (∑ k, a k) / 64 := by
    simp only [hp]
    rw [← sum_div, ← sum_div]
    ring
  change ∑ i, a i ≤ _
  linarith

theorem logarithmic_total_importance : Statements.LogarithmicTotalImportance := by
  intro G _ _ _ m s w hw H _ _ _ π v
  classical
  set r : Fin m → ℝ := fun i =>
    ‖π i (s i) (v i) - v i‖ ^ 2 / (∑ l, w l * ‖π i (s l) (v i) - v i‖ ^ 2)
  set σ := Tuple.sort fun i => -r i
  have hmono : Monotone ((fun i => -r i) ∘ σ) := Tuple.monotone_sort _
  have h := total_importance_le_of_antitone (fun k => s (σ k)) (fun k => w (σ k))
    (fun k => hw (σ k)) (H := fun k => H (σ k)) (fun k => π (σ k)) (fun k => v (σ k))
    (fun i j hij => by
      have hm := hmono hij
      simp only [Function.comp_apply, neg_le_neg_iff] at hm
      have e : ∀ k, (∑ l, w (σ l) * ‖π (σ k) (s (σ l)) (v (σ k)) - v (σ k)‖ ^ 2) =
          ∑ l, w l * ‖π (σ k) (s l) (v (σ k)) - v (σ k)‖ ^ 2 := fun k =>
        Equiv.sum_comp σ fun l => w l * ‖π (σ k) (s l) (v (σ k)) - v (σ k)‖ ^ 2
      rw [e, e]
      exact hm)
  have e : ∀ k, (∑ j, w (σ j) * ‖π (σ k) (s (σ j)) (v (σ k)) - v (σ k)‖ ^ 2) =
      ∑ j, w j * ‖π (σ k) (s j) (v (σ k)) - v (σ k)‖ ^ 2 := fun k =>
    Equiv.sum_comp σ fun j => w j * ‖π (σ k) (s j) (v (σ k)) - v (σ k)‖ ^ 2
  simp only [e] at h
  rw [← Equiv.sum_comp σ (fun i => w i * ‖π i (s i) (v i) - v i‖ ^ 2 /
    (∑ j, w j * ‖π i (s j) (v i) - v i‖ ^ 2))]
  exact h

end B0088
