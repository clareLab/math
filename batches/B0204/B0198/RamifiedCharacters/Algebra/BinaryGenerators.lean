module

public import B0198.RamifiedCharacters.Algebra.InertiaProduct
public import B0198.RamifiedCharacters.Algebra.SignedTranslation

public section

namespace B0198.RamifiedCharacters

open Multiplicative

variable {V : Type} [AddCommGroup V] {k : ℕ}

theorem prescribed_binary_values (hk : 0 < k) (p q : Bool) :
    ∃ f : InertiaProduct k → Bool, f (inertiaBasis k) = p ∧ f (frobeniusBasis k) = q ∧
      ∀ g h, f (g * h) = (f g ^^ f h) := by
  let r (b : Bool) : Multiplicative Binary := ofAdd (if b then 1 else 0)
  let d (a : Multiplicative Binary) : Bool := decide (a.toAdd = 1)
  have he : ∀ a : Multiplicative Binary, a ^ 2 = 1 := by decide
  have hd : ∀ a b, d (a * b) = (d a ^^ d b) := by unfold d; decide
  have dr : ∀ b, d (r b) = b := by unfold d r; decide
  have ey : r q ^ (2 ^ k : ℕ) = 1 := by
    obtain ⟨m, hm⟩ := dvd_pow_self (2 : ℕ) hk.ne'
    rw [hm, pow_mul, he, one_pow]
  obtain ⟨f, fx, fy⟩ := inertia_product_hom (r p) (r q) (he _) ey (Commute.all _ _)
  exact ⟨fun g => d (f g), by simp only [fx, dr], by simp only [fy, dr],
    fun g h => by simp only [map_mul, hd]⟩

theorem prescribed_translation (hk : 0 < k) (b lam t : Bool) :
    ∃ a : SignedTranslation (InertiaProduct k),
      a.s (inertiaBasis k) = (!lam) ∧ a.s (frobeniusBasis k) = (lam && t) ∧
      a.i (inertiaBasis k) = ⟨!b, b⟩ ∧ a.i (frobeniusBasis k) = ⟨!b && t, b && t⟩ := by
  obtain ⟨s, sx, sy, sm⟩ := prescribed_binary_values hk (!lam) (lam && t)
  obtain ⟨u, ux, uy, um⟩ := prescribed_binary_values hk (!b) (!b && t)
  obtain ⟨a, ax, ay, am⟩ := prescribed_binary_values hk b (b && t)
  refine ⟨⟨s, fun g => ⟨u g, a g⟩, sm, ?_⟩, sx, sy, ?_, ?_⟩
  · intro g h
    simp only [compose, um, am]
  · change Bits.mk (u _) (a _) = _
    rw [ux, ax]
  change Bits.mk (u _) (a _) = _
  rw [uy, ay]

theorem four_exponent (hk : 2 ≤ k) (h4 : ∀ z : V, z + z + (z + z) = 0)
    (x : V) : (2 ^ k : ℕ) • x = 0 := by
  obtain ⟨m, hm⟩ := pow_dvd_pow (2 : ℕ) hk
  rw [hm, Nat.mul_comm, mul_smul, pow_two, mul_smul, two_smul, two_smul, h4, smul_zero]

theorem prescribed_additive (hk : 2 ≤ k) (h4 : ∀ z : V, z + z + (z + z) = 0) (x : V) :
    ∃ f : InertiaProduct k → V, f (inertiaBasis k) = 0 ∧ f (frobeniusBasis k) = x ∧
      ∀ g h, f (g * h) = f g + f h := by
  have hy : (ofAdd x) ^ (2 ^ k : ℕ) = 1 := by
    apply toAdd.injective
    rw [toAdd_pow, four_exponent hk h4, toAdd_one]
  obtain ⟨f, fx, fy⟩ := inertia_product_hom 1 (ofAdd x) (one_pow _) hy (Commute.one_left _)
  refine ⟨fun g => (f g).toAdd, ?_, ?_, fun g h => by simp only [map_mul, toAdd_mul]⟩
  · simp only [fx, toAdd_one]
  simp only [fy, toAdd_ofAdd]

end B0198.RamifiedCharacters
