module

public import B0199.Moment.Algebra.Conditions
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid

public section

namespace B0199.Moment.Algebra

open Filter Topology Finset

theorem powerTruncation : PowerTruncation := by
  intro p hp1 d n hn
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have he : indicatorR (0 < n) = 1 - ∏ i : Fin (d + 1), (1 - (n : ℝ) / (p : ℝ) ^ i.val) := by
    rcases hn with rfl | ⟨i, hi, rfl⟩
    · simp [indicatorR]
    · rw [prod_eq_zero (mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (d + 1)))
        (by push_cast; rw [div_self (pow_pos hp0 i).ne', sub_self])]
      simp [indicatorR, Nat.pos_of_ne_zero (pow_ne_zero i (by omega : p ≠ 0))]
  refine ⟨he, ?_⟩
  intro T _ P ht hP w
  constructor
  · rw [he]
    let g := fun (i : Fin (d + 1)) (t : Option T) =>
      w i t * t.elim 1 (fun a => indicatorR (P a))
    have hg : ∀ i, ∑ t, g i t = 1 - (n : ℝ) / (p : ℝ) ^ i.val := by
      intro i
      rw [univ_option, sum_insertNone]
      simp only [g, w, Option.elim, one_mul, ← mul_sum, ← hP]
      ring
    simp_rw [← hg]
    rw [Fintype.prod_sum]
  · have hw : ∀ (i : Fin (d + 1)) (t : Option T), |w i t| ≤ 1 := by
      intro i t
      cases t with
      | none => simp [w]
      | some a =>
        change |-(1 / (p : ℝ) ^ i.val)| ≤ 1
        rw [abs_neg, abs_of_nonneg (by positivity)]
        exact div_le_self (by norm_num) (one_le_pow₀ (by exact_mod_cast hp1))
    have h : (Fintype.card T : ℝ) ≤ (p : ℝ) ^ d := by exact_mod_cast ht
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

theorem sum_root_pow {p : ℕ} [Fact p.Prime] {w : ℂ} (hw : w ^ p = 1) :
    ∑ c : ZMod p, w ^ c.val = if w = 1 then (p : ℂ) else 0 := by
  split_ifs with h1
  · simp [h1, ZMod.card]
  · have hpow : ∀ a : ℕ, w ^ a = w ^ (a % p) := fun a => by
      conv_lhs => rw [← Nat.mod_add_div a p, pow_add, pow_mul, hw, one_pow, mul_one]
    have hshift : w * ∑ c : ZMod p, w ^ c.val = ∑ c : ZMod p, w ^ c.val := by
      rw [mul_sum]
      have e : ∀ c : ZMod p, w * w ^ c.val = w ^ (c + 1).val := by
        intro c
        rw [← pow_succ', hpow (c.val + 1), ZMod.val_add, ZMod.val_one, hpow ((c.val + 1) % p),
          Nat.mod_mod]
      simp_rw [e]
      exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun c => rfl)
    have : (w - 1) * ∑ c : ZMod p, w ^ c.val = 0 := by
      rw [sub_mul, hshift, one_mul, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1)

set_option linter.deprecated false in
theorem phase_count_prime {p : ℕ} [hp : Fact p.Prime] {I : Type} (s t : Finset I)
    (z : ZMod p → I → ℂ) (ht : t ⊆ s)
    (hroot : ∀ i ∈ s, ∃ w : ℂ, w ^ p = 1 ∧ ∀ c, z c i = w ^ c.val)
    (hone : ∀ i ∈ t, z 1 i = 1) (hzero : ∀ i ∈ s, z 0 i = 1) :
    (p : ℝ) * t.card ≤ s.card + ∑ c ∈ univ.erase (0 : ZMod p), ‖∑ i ∈ s, z c i‖ := by
  classical
  have hb : ∀ i ∈ s, (if i ∈ t then (p : ℝ) else 0) ≤ (∑ c : ZMod p, z c i).re := by
    intro i hi
    obtain ⟨w, hwp, hwz⟩ := hroot i hi
    simp_rw [hwz]
    rw [sum_root_pow hwp]
    by_cases h1 : i ∈ t
    · have hw1 : w = 1 := by
        have := hone i h1
        rwa [hwz, ZMod.val_one, pow_one] at this
      simp [h1, hw1]
    · rw [if_neg h1]
      split_ifs <;> simp
  have h := sum_le_sum hb
  rw [← sum_filter, show s.filter (· ∈ t) = t from by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => ht hi), sum_const, nsmul_eq_mul] at h
  rw [mul_comm]
  refine h.trans ?_
  rw [← Complex.re_sum, sum_comm, ← add_sum_erase _ _ (mem_univ (0 : ZMod p)), Complex.add_re,
    sum_congr rfl hzero, sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re, Complex.re_sum]
  gcongr with c _
  exact (Complex.re_le_norm _)

theorem stepDescent : StepDescent := by
  intro p hp Ω I _ P s z N K C hN hs0 hup hnest hz hroot hphase
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hrec : ∀ R : ℕ, 1 ≤ R → ∀ l, ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop,
      ((s R (l + 1) X).card : ℝ) / N X ≤ ((s R l X).card : ℝ) / N X / p + ε := by
    intro R hR l ε hε
    have hsum : Tendsto (fun X => ∑ c ∈ univ.erase (0 : ZMod p),
        ‖∑ i ∈ s R l X, z c R l X i‖ / N X) atTop (𝓝 0) := by
      have := tendsto_finsetSum (univ.erase (0 : ZMod p)) (fun c hc =>
        hphase R hR l c (mem_erase.mp hc).1)
      simpa using this
    filter_upwards [hN, hsum.eventually (gt_mem_nhds (mul_pos hp0 hε))] with X hNX hsX
    have hc := phase_count_prime (s R l X) (s R (l + 1) X) (fun c => z c R l X) (hnest R l X)
      (fun i _ => hroot R l X i) (fun i hi => (hz R l X i 1).2.2 hi)
      (fun i _ => (hz R l X i 0).2.1)
    rw [← sum_div] at hsX
    set E := ∑ c ∈ univ.erase (0 : ZMod p), ‖∑ i ∈ s R l X, z c R l X i‖
    have h1 : (p : ℝ) * ((s R (l + 1) X).card / N X) ≤ (s R l X).card / N X + E / N X := by
      have := div_le_div_of_nonneg_right hc hNX.le
      rwa [mul_div_assoc, add_div] at this
    calc ((s R (l + 1) X).card : ℝ) / N X = (p * ((s R (l + 1) X).card / N X)) / p := by
          field_simp
      _ ≤ ((s R l X).card / N X + E / N X) / p := by gcongr
      _ ≤ ((s R l X).card : ℝ) / N X / p + ε := by
          rw [add_div]
          gcongr
          rw [div_le_iff₀ hp0]
          linarith
  have level : ∀ R : ℕ, 1 ≤ R → ∀ l, ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop,
      ((s R l X).card : ℝ) / N X ≤ |K| * (R : ℝ) ^ 2 / p ^ l + ε := by
    intro R hR l
    induction l with
    | zero =>
      intro ε hε
      filter_upwards [hN, hs0 R hR] with X hNX hsX
      rw [pow_zero, div_one, div_le_iff₀ hNX]
      have h5 : K * (R : ℝ) ^ 2 * N X ≤ |K| * (R : ℝ) ^ 2 * N X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _))
          hNX.le
      have h6 : 0 ≤ ε * N X := (mul_pos hε hNX).le
      linarith [show (|K| * (R : ℝ) ^ 2 + ε) * N X = |K| * (R : ℝ) ^ 2 * N X + ε * N X by ring]
    | succ l ih =>
      intro ε hε
      filter_upwards [ih (ε / 2) (by positivity), hrec R hR l (ε / 2) (by positivity)]
        with X h1 h2
      have h3 : ((s R l X).card : ℝ) / N X / p ≤ (|K| * (R : ℝ) ^ 2 / p ^ l + ε / 2) / p :=
        div_le_div_of_nonneg_right h1 hp0.le
      have h4 : (|K| * (R : ℝ) ^ 2 / p ^ l + ε / 2) / p ≤
          |K| * (R : ℝ) ^ 2 / p ^ (l + 1) + ε / 2 := by
        rw [add_div, div_div, ← pow_succ]
        have := div_le_self (by positivity : (0 : ℝ) ≤ ε / 2) hp1.le
        linarith
      linarith
  have bound : ∀ R : ℕ, 1 ≤ R → ∀ l, ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop,
      eventCount P X / N X ≤ C / R + |K| * (R : ℝ) ^ 2 / p ^ l + ε := by
    intro R hR l ε hε
    filter_upwards [level R hR l (ε / 2) (by positivity), hup R hR l (ε / 2) (by positivity)]
      with X h1 h2
    linarith
  have hnonneg : ∀ᶠ X in atTop, 0 ≤ eventCount P X / N X := by
    filter_upwards [hN] with X hX
    exact div_nonneg (by unfold eventCount; positivity) hX.le
  refine tendsto_order.2 ⟨fun a ha => hnonneg.mono fun X hX => ha.trans_le hX, fun ε hε => ?_⟩
  obtain ⟨R, hR, hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat |C|).eventually
      (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
  have ht : Tendsto (fun l : ℕ => |K| * (R : ℝ) ^ 2 / p ^ l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp1)
  obtain ⟨l, hl⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  filter_upwards [bound R hR l (ε / 3) (by positivity)] with X hX
  have hC : C / R ≤ |C| / R := div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
  linarith

end B0199.Moment.Algebra
