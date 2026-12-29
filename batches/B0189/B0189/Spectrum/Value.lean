module

public import B0189.Spectrum.Extension

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

namespace SemiringOrder

variable {S : Type} [CommSemiring S] {R : S → S → Prop}

theorem Cancellative.reflect (hr : Cancellative R) {m n : ℕ} (h : R m n) : m ≤ n := by
  by_contra! hlt
  have hh := hr.trans (hr.cast_mono (Nat.succ_le_of_lt hlt)) h
  exact hr.proper (hr.cancel n (rel_eq hh (by rw [Nat.cast_succ, add_comm]) (zero_add _).symm))

def value (R : S → S → Prop) (x : S) : ℝ :=
  sInf {y : ℝ | ∃ m n : ℕ, 0 < n ∧ R (n * x) m ∧ y = m / (n : ℝ)}

variable (hr : Cancellative R)
include hr

omit hr in
theorem upper_value {x : S} {m n : ℕ} (hn : 0 < n) (h : R (n * x) m) :
    value R x ≤ m / (n : ℝ) := by
  unfold value
  refine csInf_le ?_ ⟨m, n, hn, h, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, _, rfl⟩
  positivity

theorem lower_value {x : S} {m n : ℕ} (hn : 0 < n) (h : R m (n * x)) :
    m / (n : ℝ) ≤ value R x := by
  obtain ⟨k, hk⟩ := hr.upper x
  unfold value
  refine le_csInf ⟨_, k, 1, one_pos, by simpa using hk, rfl⟩ ?_
  rintro _ ⟨a, b, hb, ha, rfl⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : R (↑(m * b : ℕ)) (↑(a * n : ℕ)) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    exact hr.trans (hr.mul b h) (rel_eq (hr.mul n ha) (by ring) rfl)
  exact_mod_cast hr.reflect he

theorem value_cast (n : ℕ) : value R (n : S) = n := by
  have h : R ((↑(1 : ℕ) : S) * n) n := by simpa using hr.refl (n : S)
  have h' : R (n : S) ((↑(1 : ℕ) : S) * n) := by simpa using hr.refl (n : S)
  simpa using le_antisymm (upper_value one_pos h) (lower_value hr one_pos h')

theorem value_mono {x y : S} (h : R x y) : value R x ≤ value R y := by
  obtain ⟨k, hk⟩ := hr.upper y
  unfold value
  refine le_csInf ⟨_, k, 1, one_pos, by simpa using hk, rfl⟩ ?_
  rintro _ ⟨m, n, hn, hm, rfl⟩
  exact upper_value hn (hr.trans (rel_eq (hr.mul n h) (mul_comm _ _) (mul_comm _ _)) hm)

variable (ht : ∀ a b, R a b ∨ R b a)
include ht

theorem exists_bounds (x : S) :
    ∃ u : ℕ → ℕ, ∀ n : ℕ, R (u n) (n * x) ∧ R (n * x) ↑(u n + 1) := by
  classical
  suffices ∀ n : ℕ, ∃ k : ℕ, R k (n * x) ∧ R (n * x) ↑(k + 1) from Classical.axiomOfChoice this
  intro n
  let P := fun k : ℕ => R (n * x) k
  have hp : ∃ k, P k := hr.upper _
  have hs := Nat.find_spec hp
  cases he : Nat.find hp with
  | zero =>
    rw [he] at hs
    refine ⟨0, by simpa using hr.zero (n * x), hr.trans hs (hr.cast_mono (by decide))⟩
  | succ k =>
    rw [he] at hs
    exact ⟨k, (ht _ _).resolve_right (Nat.find_min hp (show k < Nat.find hp by omega)), hs⟩

end SemiringOrder

end B0189

end
