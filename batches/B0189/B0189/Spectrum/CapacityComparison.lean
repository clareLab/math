module

public import B0189.Spectrum.IntegerComparison
public import B0189.Haemers.Separation

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

namespace SemiringOrder

theorem exists_integer_between_powers {u v : ℝ} (hu : 1 ≤ u) (hv : u < v) :
    ∃ b p : ℕ, u ^ b < p ∧ (p : ℝ) < v ^ b := by
  have hp := one_pos.trans_le hu
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (2 : ℝ) ((one_lt_div hp).mpr hv)
  rw [div_pow, lt_div_iff₀ (pow_pos hp b)] at hb
  refine ⟨b, ⌊u ^ b⌋₊ + 1, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (pow_nonneg hp.le b), one_le_pow₀ (n := b) hu]

theorem exists_pow_ge_linear (a b : ℕ) : ∃ j : ℕ, 0 < j ∧ a + j * b ≤ 2 ^ j := by
  let j := 2 * (a + b) + 1
  refine ⟨j, by unfold j; omega, ?_⟩
  have h := pow_gt_linear_mul_pow (w := 1) (m := 2) one_pos (by decide) (a + b)
  simp only [one_pow, Nat.cast_one, Nat.cast_ofNat, mul_one] at h
  have he : (a + b) * j + 1 < 2 ^ j := by exact_mod_cast h
  have hp : 1 ≤ j := by unfold j; omega
  exact le_trans (by nlinarith) he.le

variable {S : Type} [CommSemiring S] {R : S → S → Prop}

theorem capacity_comparison (hr : Compatible R) (hn : ∀ m n : ℕ, R m n → m ≤ n)
    {x : S} (hx : R (↑(2 : ℕ)) x) {u v : ℝ} (hu : 1 ≤ u)
    (hub : ∀ n m : ℕ, 0 < n → R m (x ^ n) → (m : ℝ) ≤ u ^ n)
    (hv : ∀ f : S →+* ℝ, (∀ a b, R a b → f a ≤ f b) → v ≤ f x) : v ≤ u := by
  by_contra! hlt
  obtain ⟨b, p, hb, hp⟩ := exists_integer_between_powers hu hlt
  have hu' := one_pos.trans_le hu
  have hx' : R 1 x := hr.trans (by simpa using hr.cast_mono (show 1 ≤ 2 by decide)) hx
  obtain ⟨a, c, he⟩ := integer_comparison hr hn (pow_lower hr hx' b)
    (p := p) (fun f hf => by
      rw [map_pow]
      exact hp.trans_le (pow_le_pow_left₀ (hu'.trans hlt).le (hv f hf) b))
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt u ((one_lt_div (pow_pos hu' b)).mpr hb)
  rw [div_pow, lt_div_iff₀ (pow_pos (pow_pos hu' b) l)] at hl
  obtain ⟨j, hj, hj'⟩ := exists_pow_ge_linear a (l * c)
  have he' : R (↑(a + l * j * c : ℕ)) (x ^ j) := by
    refine hr.trans (hr.cast_mono (show a + l * j * c ≤ 2 ^ j by
      rwa [mul_comm l, mul_assoc])) ?_
    suffices ∀ i : ℕ, R (↑(2 ^ i : ℕ)) (x ^ i) from this j
    intro i
    induction i with
    | zero => simp only [pow_zero, Nat.cast_one]; exact hr.refl _
    | succ i ih =>
      rw [pow_succ, Nat.cast_mul, pow_succ]
      exact hr.product ih hx
  have hc := hr.trans (he (l * j)) (hr.product he' (hr.refl _))
  rw [← pow_mul, ← pow_add] at hc
  have h := hub _ _ (by omega) hc
  rw [Nat.cast_pow, pow_mul, pow_add, pow_mul u b, pow_mul, ← mul_pow] at h
  exact (pow_lt_pow_left₀ hl (by positivity) hj.ne').not_ge h

end SemiringOrder

end B0189

end
