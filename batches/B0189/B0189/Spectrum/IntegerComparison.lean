module

public import B0189.Spectrum.Character

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

namespace SemiringOrder

variable {S : Type} [CommSemiring S] {R : S → S → Prop}

variable (hr : Compatible R)
include hr

theorem exists_multiplier (hn : ∀ m n : ℕ, R m n → m ≤ n) {x : S} {p : ℕ}
    (hu : ∀ f : S →+* ℝ, (∀ a b, R a b → f a ≤ f b) → (p : ℝ) < f x) :
    ∃ z t, z ≠ 0 ∧ R (p * z + t) (x * z + t) := by
  have hc := hr.closure hn
  have he : adjoin (additiveClosure R) x p 1 0 := by
    by_contra h
    obtain ⟨f, hf⟩ := exists_character (hc.extension x p h)
    have hle := hf _ _ (hc.adjoin_self x p)
    rw [map_natCast] at hle
    exact (hu f (fun a b hab => hf _ _ (le_adjoin _ _ _ _ (le_additiveClosure a b hab)))).not_ge hle
  obtain ⟨z, hz⟩ := he
  have hne : z ≠ 0 := by
    rintro rfl
    exact hc.proper (by simpa using hz)
  have he' : additiveClosure R (p * z) (x * z) :=
    hc.trans (rel_eq (hc.le_add (p * z) 1) rfl (add_comm _ _)) (rel_eq hz rfl (zero_add _))
  obtain ⟨t, ht⟩ := he'
  exact ⟨z, t, hne, ht⟩

theorem pow_lower {x : S} (hx : R 1 x) (n : ℕ) : R 1 (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hr.refl _
  | succ n ih => exact rel_eq (hr.product ih hx) (one_mul _) (pow_succ _ _).symm

theorem iterate_mul {p : ℕ} {x z t : S} (hx : R 1 x) (h : R (p * z + t) (x * z + t)) (k : ℕ) :
    ∃ d, R ((p : S) ^ k * z + d) (x ^ k * z + d) ∧ R d (k * x ^ k * t) := by
  induction k with
  | zero => exact ⟨0, by simpa using hr.refl z, hr.zero _⟩
  | succ k ih =>
    obtain ⟨d, hd, he⟩ := ih
    refine ⟨t + x * d, ?_, ?_⟩
    · have h₁ := hr.add (x * d) (hr.iterate h (p ^ k))
      rw [Nat.cast_pow] at h₁
      have h₂ := hr.add t (hr.mul x hd)
      exact rel_eq (hr.trans h₁ (rel_eq h₂ (by ring) rfl))
        (by rw [pow_succ]; ring) (by rw [pow_succ]; ring)
    · have h₁ := hr.mul t (pow_lower hr hx (k + 1))
      exact rel_eq (hr.sum h₁ (hr.mul x he)) (by rw [one_mul, mul_comm d x])
        (by rw [Nat.cast_succ, pow_succ]; ring)

theorem integer_comparison (hn : ∀ m n : ℕ, R m n → m ≤ n) {x : S} {p : ℕ} (hx : R 1 x)
    (hu : ∀ f : S →+* ℝ, (∀ a b, R a b → f a ≤ f b) → (p : ℝ) < f x) :
    ∃ a b : ℕ, ∀ k : ℕ, R ↑(p ^ k) (↑(a + k * b) * x ^ k) := by
  obtain ⟨z, t, hz, ht⟩ := exists_multiplier hr hn hu
  obtain ⟨a, ha⟩ := hr.upper z
  obtain ⟨b, hb⟩ := hr.upper t
  refine ⟨a, b, fun k => ?_⟩
  obtain ⟨d, hd, he⟩ := iterate_mul hr hx ht k
  have h₁ := hr.product (hr.refl ((p : S) ^ k)) (hr.lower z hz)
  rw [mul_one] at h₁
  have h₂ := hr.trans he (hr.product (hr.refl (k * x ^ k)) hb)
  have h₃ := hr.sum (hr.product (hr.refl (x ^ k)) ha) h₂
  exact rel_eq (hr.trans h₁ (hr.trans (hr.le_add _ d) (hr.trans hd h₃)))
    (by rw [Nat.cast_pow]) (by rw [Nat.cast_add, Nat.cast_mul]; ring)

end SemiringOrder

end B0189

end
