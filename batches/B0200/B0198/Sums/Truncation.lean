module

public import B0198.Sums.Defs
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

theorem truncation : Statements.Truncation := by
  intro d n hn
  have he : indicator (0 < n) = 1 - ∏ i : Fin (d + 1), (1 - (n : ℝ) / 2 ^ i.val) := by
    rcases hn with rfl | ⟨i, hi, rfl⟩
    · simp [indicator]
    · rw [prod_eq_zero (mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (d + 1))) (by simp)]
      simp [indicator, pow_pos]
  refine ⟨he, ?_⟩
  intro T _ p ht hp w
  constructor
  · rw [he]
    let g := fun (i : Fin (d + 1)) (t : Option T) =>
      w i t * t.elim 1 (fun a => indicator (p a))
    have hg : ∀ i, ∑ t, g i t = 1 - (n : ℝ) / 2 ^ i.val := by
      intro i
      rw [univ_option, sum_insertNone]
      simp only [g, w, Option.elim, one_mul, ← mul_sum, ← hp]
      ring
    simp_rw [← hg]
    rw [Fintype.prod_sum]
  · have hw : ∀ (i : Fin (d + 1)) (t : Option T), |w i t| ≤ 1 := by
      intro i t
      cases t with
      | none => simp [w]
      | some a =>
        change |-(1 / (2 : ℝ) ^ i.val)| ≤ 1
        rw [abs_neg, abs_of_nonneg (by positivity)]
        exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have h : (Fintype.card T : ℝ) ≤ 2 ^ d := by exact_mod_cast ht
    apply add_le_add_right
    calc
      _ ≤ ∑ _f : Fin (d + 1) → Option T, (1 : ℝ) := by
        apply sum_le_sum
        intro f _
        rw [abs_prod]
        exact prod_le_one₀ (s := univ) (fun i _ => abs_nonneg (w i (f i)))
          (fun i _ => hw i (f i))
      _ = ((Fintype.card T : ℝ) + 1) ^ (d + 1) := by
        simp
      _ ≤ _ := by rw [add_comm]; gcongr

lemma tendsto_zero_of_upper {f : ℕ → ℝ} (hf : ∀ X, 0 ≤ f X)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, f X < ε) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, fun ε he => h ε he⟩
  exact fun a ha => Eventually.of_forall fun X => ha.trans_le (hf X)

theorem successive_truncation : Statements.SuccessiveTruncation := by
  intro f M C hf hM hstep hrem
  have h : ∀ R : ℕ, 1 ≤ R → ∀ l : ℕ,
      upperBound f (C / R + (R : ℝ) ^ 2 / 2 ^ l) := by
    intro R hR l
    have hu : upperBound (M R (8 + 3*l)) ((R : ℝ) ^ 2 / 2 ^ l) := by
      induction l with
      | zero =>
        intro ε hε
        simp only [mul_zero, add_zero, pow_zero, div_one]
        exact Eventually.of_forall fun X => (hM R hR X).trans (le_add_of_nonneg_right hε.le)
      | succ l ih =>
        intro ε hε
        rw [Nat.mul_succ, ← add_assoc, pow_succ (2 : ℝ) l]
        filter_upwards [ih ε hε, hstep R hR (8 + 3*l) (by omega) (ε/2) (by positivity)]
          with X h1 h2
        rw [← div_div]
        linarith
    intro ε hε
    filter_upwards [hu (ε / 2) (by positivity),
      hrem R hR (8 + 3*l) (by omega) (ε / 2) (by positivity)] with X h1 h2
    linarith
  have directed : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 1 ≤ R ∧ C / R < ε / 2 ∧
      ∀ᶠ l : ℕ in atTop, C / R + (R : ℝ) ^ 2 / 2 ^ l < ε ∧
        ∃ N : ℕ, ∀ X ≥ N, f X < ε := by
    intro ε hε
    obtain ⟨R, hR, hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      ((tendsto_const_div_atTop_nhds_zero_nat C).eventually
        (gt_mem_nhds (half_pos hε)))).exists
    refine ⟨R, hR, hsmall, ?_⟩
    have ht : Tendsto (fun l : ℕ => (R : ℝ) ^ 2 / 2 ^ l) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with l hl
    have hlt : C / R + (R : ℝ) ^ 2 / 2 ^ l < ε := by linarith
    refine ⟨hlt, eventually_atTop.1 ?_⟩
    filter_upwards [h R hR l ((ε - (C/R + (R : ℝ)^2 / 2^l))/2) (by linarith)] with X hx
    linarith
  refine ⟨h, directed, tendsto_zero_of_upper hf fun ε hε => ?_⟩
  obtain ⟨_, _, _, hd⟩ := directed ε hε
  obtain ⟨_, _, N, hN⟩ := hd.exists
  exact eventually_atTop.2 ⟨N, hN⟩

lemma phase_count {I : Type} (s t : Finset I) (z : I → ℂ) (ht : t ⊆ s)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hone : ∀ i ∈ t, z i = 1) :
    2 * (t.card : ℝ) ≤ s.card + (∑ i ∈ s, z i).re := by
  classical
  have hb : ∀ i ∈ s, (if i ∈ t then (2 : ℝ) else 0) ≤ 1 + (z i).re := by
    intro i hi
    split
    · rw [hone i ‹i ∈ t›]
      norm_num
    · linarith [neg_le_abs (z i).re, Complex.abs_re_le_norm (z i), hz i hi]
  have h := sum_le_sum hb
  rw [← sum_filter, show s.filter (· ∈ t) = t from by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => ht hi)] at h
  simpa [sum_add_distrib, Complex.re_sum, mul_comm] using h

lemma phase_recurrence {I : ℕ → Type} (s t : ∀ X, Finset (I X)) (z : ∀ X, I X → ℂ)
    (N : ℕ → ℝ) (hN : ∀ X, 0 ≤ N X) (ht : ∀ X, t X ⊆ s X)
    (hz : ∀ X i, i ∈ s X → ‖z X i‖ ≤ 1) (hone : ∀ X i, i ∈ t X → z X i = 1)
    (hc : Tendsto (fun X => (∑ i ∈ s X, z X i).re / N X) atTop (𝓝 0)) :
    upperBound (fun X => (t X).card / N X - (s X).card / N X / 2) 0 := by
  intro ε hε
  filter_upwards [hc.eventually (gt_mem_nhds hε)] with X hx
  have h := div_le_div_of_nonneg_right
    (phase_count (s X) (t X) (z X) (ht X) (hz X) (hone X)) (hN X)
  rw [add_div, mul_div_assoc] at h
  linarith

end B0198.Sums
