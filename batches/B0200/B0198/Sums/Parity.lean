module

public import B0198.Sums.Moments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

variable {Ω : ℕ → Type} [∀ X, Fintype (Ω X)]

lemma indicator_le_one (P : Prop) : indicator P ≤ 1 := by
  unfold indicator
  split <;> simp

lemma parity_test (r : ∀ X, Ω X → ℕ) (P : ∀ X, Ω X → Prop)
    (he : vanishes (fun X x => r X x - 1))
    (hb : Tendsto (mass (fun X x => ¬ (P X x ↔ Odd (r X x)))) atTop (𝓝 0))
    (h : ℕ) (hh : 0 < h) (f : ℕ → Prop → ℝ) (g : Prop → ℝ)
    (hf : ∀ n p, 0 ≤ f n p ∧ (f n p ≤ 1 ∨ f n p = (n : ℝ) ^ h))
    (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (h0 : f 0 False = g False) (h1 : f 1 True = g True)
    (ρ : ℝ) (ht : Tendsto (fun X => 𝔼 x, g (P X x)) atTop (𝓝 ρ)) :
    Tendsto (fun X => 𝔼 x, f (r X x) (P X x)) atTop (𝓝 ρ) := by
  let d := fun (n : ℕ) (p : Prop) =>
    indicator (¬ (p ↔ Odd n)) + (2 : ℝ)^h * ((n - 1 : ℕ) : ℝ)^h
  have hd : Tendsto (fun X => 𝔼 x, d (r X x) (P X x)) atTop (𝓝 0) := by
    simpa only [d, expect_add_distrib, ← mul_expect, mass, moment, mul_zero, add_zero]
      using hb.add ((he h hh).const_mul ((2 : ℝ)^h))
  have hs : ∀ n p, g p - d n p ≤ f n p ∧ f n p ≤ g p + d n p := by
    intro n p
    have hg' := hg p
    obtain ⟨hl, hu⟩ := hf n p
    by_cases hn : n ≤ 1
    · have hsmall : f n p ≤ 1 := by
        rcases hu with hu | hu
        · exact hu
        rw [hu]
        exact pow_le_one₀ (by positivity) (by exact_mod_cast hn)
      by_cases hp : p ↔ Odd n
      · have heq : f n p = g p := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
          · have hp' : p = False := propext (by simpa using hp)
            rwa [hp']
          · have hp' : p = True := propext (by simpa using hp)
            rwa [hp']
        have hd' : 0 ≤ d n p := add_nonneg (indicator_nonneg _) (by positivity)
        constructor <;> linarith
      · have hd' : 1 ≤ d n p := by
          unfold d
          rw [indicator_eq hp]
          exact le_add_of_nonneg_right (by positivity)
        constructor <;> linarith
    have h2 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
    have hd' : (n : ℝ)^h ≤ d n p := by
      unfold d
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) h2 _).trans
        (le_add_of_nonneg_left (indicator_nonneg _))
    have ht' : 1 ≤ (n : ℝ)^h := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    rcases hu with hu | hu <;> constructor <;> linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto _ _ (𝓝 ρ) from by simpa only [sub_zero] using ht.sub hd)
    (show Tendsto _ _ (𝓝 ρ) from by simpa only [add_zero] using ht.add hd) ?_ ?_
  · intro X
    dsimp only
    rw [← expect_sub_distrib]
    exact expect_le_expect fun x _ => (hs _ _).1
  · intro X
    dsimp only
    rw [← expect_add_distrib]
    exact expect_le_expect fun x _ => (hs _ _).2

theorem parity_moments : Statements.ParityMoments := by
  intro Ω _ _ r P ρ he hp hb
  have ht := parity_test r P he hb 1 one_pos
  have hi : ∀ p, 0 ≤ indicator p ∧ indicator p ≤ 1 :=
    fun p => ⟨indicator_nonneg _, indicator_le_one _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ht (fun n p => indicator ((n : ℝ) = indicator p)) (fun _ => 1)
      (fun _ _ => ⟨indicator_nonneg _, .inl (indicator_le_one _)⟩)
      (by simp) (by simp [indicator]) (by simp [indicator]) 1 ?_
    simpa only [Fintype.expect_const] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ)))
  · refine ht (fun n _ => indicator (n = 0)) (fun p => 1 - indicator p)
      (fun _ _ => ⟨indicator_nonneg _, .inl (indicator_le_one _)⟩)
      (fun p => ⟨sub_nonneg.mpr (hi p).2, sub_le_self _ (hi p).1⟩)
      (by simp [indicator]) (by simp [indicator]) (1 - ρ) ?_
    simp only [expect_sub_distrib, Fintype.expect_const]
    exact tendsto_const_nhds.sub hp
  · exact ht (fun n _ => indicator (n = 1)) indicator
      (fun _ _ => ⟨indicator_nonneg _, .inl (indicator_le_one _)⟩)
      hi (by simp [indicator]) (by simp [indicator]) ρ hp
  · refine ht (fun n _ => indicator (2 ≤ n)) (fun _ => 0)
      (fun _ _ => ⟨indicator_nonneg _, .inl (indicator_le_one _)⟩)
      (by simp) (by simp [indicator]) (by simp [indicator]) 0 ?_
    simp
  · intro h hh
    exact parity_test r P he hb h hh (fun n _ => (n : ℝ)^h) indicator
      (fun _ _ => ⟨by positivity, .inr rfl⟩) hi
      (by simp [indicator, zero_pow hh.ne']) (by simp [indicator]) ρ hp

end B0198.Sums
