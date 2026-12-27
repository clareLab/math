module

public import B0160.Prism.Orientation
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace B0160

theorem card_mul_sum_comp_eq {G H : Type*} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H]
    (φ : G →+ H) (hφ : Function.Surjective φ) (f : H → ℝ) :
    (Fintype.card H : ℝ) * ∑ g, f (φ g) = Fintype.card G * ∑ q, f q := by
  have h1 : ∀ q, ∑ g, f (φ g) = ∑ g, f (φ g + q) := fun q => by
    obtain ⟨g₀, rfl⟩ := hφ q
    exact (Fintype.sum_equiv (Equiv.addRight g₀) (fun g => f (φ g + φ g₀)) (fun g => f (φ g))
      fun g => by simp [map_add]).symm
  calc (Fintype.card H : ℝ) * ∑ g, f (φ g) = ∑ _q : H, ∑ g, f (φ g) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ q, ∑ g, f (φ g + q) := Finset.sum_congr rfl fun q _ => h1 q
    _ = ∑ g, ∑ q, f (φ g + q) := Finset.sum_comm
    _ = ∑ _g : G, ∑ q, f q := Finset.sum_congr rfl fun g _ =>
        Fintype.sum_equiv (Equiv.addLeft (φ g)) _ _ fun _ => rfl
    _ = Fintype.card G * ∑ q, f q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_sum_add_eq {A : Type*} [AddGroup A] [Fintype A] (f : A → ℝ) :
    ∑ x, ∑ y, f (x + y) = Fintype.card A * ∑ u, f u := by
  calc ∑ x, ∑ y, f (x + y) = ∑ _x : A, ∑ u, f u := Finset.sum_congr rfl fun x _ =>
        Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
    _ = Fintype.card A * ∑ u, f u := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {A : Type*} [AddCommGroup A]

def circulationPair (e e' : Fin (9 + 9 + 6)) : (Fin 9 → A) →+ A × A where
  toFun ω := (circulation ω e, circulation ω e')
  map_zero' := by simp [circulation]
  map_add' ω ω' := by simp [circulation, smul_add, Finset.sum_add_distrib]

theorem circulationPair_apply (e e' : Fin (9 + 9 + 6)) (ω : Fin 9 → A) :
    circulationPair e e' ω = (circulation ω e, circulation ω e') :=
  rfl

theorem circulation_single (κ : Fin 9) (x : A) (g : Fin (9 + 9 + 6)) :
    circulation (Pi.single κ x) g = (cycleEdges κ).count g • x := by
  unfold circulation
  rw [Finset.sum_eq_single κ]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ κ) h

theorem circulationPair_surjective (e e' : Fin (9 + 9 + 6))
    (hsep : ∃ κ κ', (cycleEdges κ).count e = 1 ∧ (cycleEdges κ).count e' = 0 ∧
      (cycleEdges κ').count e = 0 ∧ (cycleEdges κ').count e' = 1) :
    Function.Surjective (circulationPair (A := A) e e') := by
  obtain ⟨κ, κ', h1, h2, h3, h4⟩ := hsep
  rintro ⟨x, y⟩
  refine ⟨Pi.single κ x + Pi.single κ' y, ?_⟩
  rw [map_add, circulationPair_apply, circulationPair_apply, circulation_single,
    circulation_single, circulation_single, circulation_single, h1, h2, h3, h4]
  simp

variable [Fintype A]

theorem sum_circulation_pair (e e' : Fin (9 + 9 + 6))
    (hsep : ∃ κ κ', (cycleEdges κ).count e = 1 ∧ (cycleEdges κ).count e' = 0 ∧
      (cycleEdges κ').count e = 0 ∧ (cycleEdges κ').count e' = 1) (h : A → A → ℝ) (s t : A) :
    ∑ ω : Fin 9 → A, h (s + circulation ω e) (t + circulation ω e') =
      Fintype.card A ^ 7 * ∑ x, ∑ y, h x y := by
  have h1 := card_mul_sum_comp_eq (circulationPair (A := A) e e')
    (circulationPair_surjective e e' hsep) fun q => h (s + q.1) (t + q.2)
  have h2 : ∑ q : A × A, h (s + q.1) (t + q.2) = ∑ x, ∑ y, h x y := by
    rw [Fintype.sum_prod_type]
    calc ∑ x, ∑ y, h (s + (x, y).1) (t + (x, y).2) = ∑ x, ∑ y, h x (t + y) :=
          Fintype.sum_equiv (Equiv.addLeft s) _ (fun x => ∑ y, h x (t + y)) fun _ => rfl
      _ = ∑ x, ∑ y, h x y := Finset.sum_congr rfl fun x _ =>
          Fintype.sum_equiv (Equiv.addLeft t) _ _ fun _ => rfl
  simp only [circulationPair_apply] at h1
  rw [h2] at h1
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow] at h1
  have hpos : (Fintype.card A : ℝ) * Fintype.card A ≠ 0 := by
    have : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    positivity
  refine mul_left_cancel₀ hpos (h1.trans ?_)
  ring

theorem sum_weighted_circulation {P : Type*} [Fintype P] (e e' : Fin (9 + 9 + 6))
    (hsep : ∃ κ κ', (cycleEdges κ).count e = 1 ∧ (cycleEdges κ).count e' = 0 ∧
      (cycleEdges κ').count e = 0 ∧ (cycleEdges κ').count e' = 1) (w : P → ℝ) (s t : P → A)
    (h : A → A → ℝ) :
    ∑ ω : Fin 9 → A, ∑ p, w p * h (s p + circulation ω e) (t p + circulation ω e') =
      (∑ p, w p) * (Fintype.card A ^ 7 * ∑ x, ∑ y, h x y) := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, sum_circulation_pair e e' hsep h (s p) (t p)]

end B0160
