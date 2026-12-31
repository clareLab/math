module

public import B0198.Sums.Parity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

theorem subfamily : Statements.Subfamily := by
  intro Ω _ s f hf hs ht
  obtain ⟨c, hc, h⟩ := hs
  have hu : Tendsto (fun X => (𝔼 x, f X x) / c) atTop (𝓝 0) := by
    simpa using ht.div_const c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun X => expect_nonneg fun x _ => hf X x) ?_
  filter_upwards [h] with X hx
  rw [le_div_iff₀ hc, mul_comm]
  refine (mul_le_mul_of_nonneg_right hx (expect_nonneg fun x _ => hf X x)).trans ?_
  rw [div_mul_eq_mul_div, card_mul_expect, Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf X x))
    (Nat.cast_nonneg _)

lemma power_sum {I : Type} [Fintype I] (r : I → ℕ) {h : ℕ} (hh : 0 < h) :
    ((∑ i, r i : ℕ) : ℝ)^h ≤ (Fintype.card I : ℝ)^h * ∑ i, (r i : ℝ)^h := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he => simp [zero_pow hh.ne']
  | inr he =>
    obtain ⟨i, _, hi⟩ := exists_max_image univ r univ_nonempty
    have hu : ∑ j, r j ≤ Fintype.card I * r i := by
      simpa using sum_le_sum (s := univ) (fun j hj => hi j hj)
    have ht : ((∑ j, r j : ℕ) : ℝ) ≤ (Fintype.card I : ℝ) * r i := by exact_mod_cast hu
    refine (pow_le_pow_left₀ (by positivity) ht h).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => (r j : ℝ)^h) (fun j _ => by positivity) (mem_univ i))
      (by positivity)

theorem finite_lists : Statements.FiniteLists := by
  intro Ω _ _ I _ r hr
  let S := fun X x => ∑ i, r i X x
  have hS : vanishes S := by
    intro h hh
    have ht : Tendsto (fun X => (Fintype.card I : ℝ)^h * ∑ i, moment (r i) h X)
        atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum univ (fun i _ => hr i h hh)).const_mul
        ((Fintype.card I : ℝ)^h)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun X => expect_nonneg fun x _ => by positivity) ?_
    intro X
    simp only [moment, ← expect_sum_comm, mul_expect]
    exact expect_le_expect fun x _ => power_sum (fun i => r i X x) hh
  refine ⟨hS, ?_⟩
  have ht : Tendsto (fun X => 1 - moment S 1 X) atTop (𝓝 1) := by
    simpa using (hS 1 one_pos).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_
    (fun X => expect_le univ_nonempty fun x _ => indicator_le_one _)
  intro X
  simp only [moment, mass, pow_one]
  rw [← Fintype.expect_const (ι := Ω X) (1 : ℝ), ← expect_sub_distrib]
  apply expect_le_expect
  intro x _
  by_cases h : ∀ i, r i X x = 0
  · rw [indicator_eq h]
    exact sub_le_self _ (Nat.cast_nonneg _)
  · rw [indicator_zero h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hp : 1 ≤ S X x := (Nat.one_le_iff_ne_zero.mpr hi).trans
      (single_le_sum (f := fun j => r j X x) (fun j _ => Nat.zero_le _) (mem_univ i))
    exact sub_nonpos.mpr (by exact_mod_cast hp)

end B0198.Sums
