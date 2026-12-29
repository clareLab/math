module

public import B0189.Spectrum.Order

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

namespace SemiringOrder

variable {S : Type} [CommSemiring S] {R : S → S → Prop}

structure Compatible (R : S → S → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ {a b c}, R a b → R b c → R a c
  add : ∀ {a b} c, R a b → R (a + c) (b + c)
  mul : ∀ {a b} c, R a b → R (a * c) (b * c)
  zero : ∀ a, R 0 a
  lower : ∀ a, a ≠ 0 → R 1 a
  upper : ∀ a, ∃ n : ℕ, R a n

structure Cancellative (R : S → S → Prop) : Prop extends Compatible R where
  cancel : ∀ {a b} c, R (a + c) (b + c) → R a b
  proper : ¬ R 1 0

def additiveClosure (R : S → S → Prop) (a b : S) : Prop := ∃ c, R (a + c) (b + c)

omit [CommSemiring S] in
theorem rel_eq {a b a' b' : S} (h : R a b) (ha : a = a') (hb : b = b') : R a' b' :=
  ha ▸ hb ▸ h

theorem le_additiveClosure : R ≤ additiveClosure R :=
  fun _ _ h => ⟨0, by simpa using h⟩

namespace Compatible

variable (hr : Compatible R)
include hr

theorem sum {a b c d} (h : R a b) (h' : R c d) : R (a + c) (b + d) :=
  hr.trans (hr.add c h) (rel_eq (hr.add b h') (add_comm _ _) (add_comm _ _))

theorem product {a b c d} (h : R a b) (h' : R c d) : R (a * c) (b * d) :=
  hr.trans (hr.mul c h) (rel_eq (hr.mul b h') (mul_comm _ _) (mul_comm _ _))

theorem le_add (a b) : R a (a + b) := rel_eq (hr.sum (hr.refl a) (hr.zero b)) (add_zero _) rfl

theorem cast_mono {m n : ℕ} (hmn : m ≤ n) : R m n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.cast_add]
  exact hr.le_add _ _

theorem iterate {a b c} (h : R (a + c) (b + c)) (n : ℕ) :
    R (n * a + c) (n * b + c) := by
  induction n with
  | zero => simpa using hr.refl c
  | succ n ih =>
    have h₁ := hr.add a ih
    have h₂ := hr.add ((n : S) * b) h
    exact rel_eq (hr.trans h₁ (rel_eq h₂ (by ring) rfl))
      (by rw [Nat.cast_succ]; ring) (by rw [Nat.cast_succ]; ring)

theorem closure (hn : ∀ m n : ℕ, R m n → m ≤ n) : Cancellative (additiveClosure R) where
  refl a := le_additiveClosure _ _ (hr.refl a)
  trans := by
    rintro a b c ⟨d, hd⟩ ⟨e, he⟩
    refine ⟨d + e, ?_⟩
    exact rel_eq (hr.trans (hr.add e hd) (rel_eq (hr.add d he) (by ring) rfl)) (by ring) (by ring)
  add := by
    rintro a b c ⟨d, hd⟩
    exact ⟨d, rel_eq (hr.add c hd) (by ring) (by ring)⟩
  mul := by
    rintro a b c ⟨d, hd⟩
    exact ⟨d * c, rel_eq (hr.mul c hd) (by ring) (by ring)⟩
  zero a := le_additiveClosure _ _ (hr.zero a)
  lower a ha := le_additiveClosure _ _ (hr.lower a ha)
  upper a := by
    obtain ⟨n, h⟩ := hr.upper a
    exact ⟨n, le_additiveClosure _ _ h⟩
  cancel := by
    rintro a b c ⟨d, hd⟩
    exact ⟨c + d, rel_eq hd (add_assoc _ _ _) (add_assoc _ _ _)⟩
  proper := by
    rintro ⟨d, hd⟩
    obtain ⟨n, he⟩ := hr.upper d
    have h := hr.iterate hd (n + 1)
    rw [mul_one, mul_zero, zero_add] at h
    exact Nat.not_succ_le_self n (hn _ _ (hr.trans (hr.le_add _ d) (hr.trans h he)))

end Compatible

end SemiringOrder

end B0189

end
