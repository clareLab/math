module

public import B0192.CrossedProduct.AmalgamSection

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B G P : Type u} [Group A] [Group B] [Group G] [Group P]
  {l : A →* G} {r : B →* G} {a : A} {b : B}
  {i : A →* P} {j : B →* P} {q : P →* G} (hl : ∀ x, q (i x) = l x)
  (hr : ∀ y, q (j y) = r y)

theorem IsAmalgam.exists_coordinates (h : IsAmalgam i j 1 1) (q : P →* G)
    (c : G → FreeGroup G) :
    ∃ f : P → FreeGroup G, f 1 = 1 ∧ (∀ p x, f (p * i x) = f p) ∧
      (∀ p y, f (p * j y) = f p * c (q p) * (c (q (p * j y)))⁻¹) ∧
      ∀ p p', q p = q p' → ∀ u, f (p * u) = f p * (f p')⁻¹ * f (p' * u) := by
  obtain ⟨f, h1, hx, hy⟩ := h.exists_section (1 : A →* FreeGroup G) 1
    (c ∘ q) (by simp)
  have hl' (p x) : f (p * i x) = f p := by simpa using hx p x
  have hr' (p y) : f (p * j y) = f p * c (q p) * (c (q (p * j y)))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    simpa using hy p y
  refine ⟨f, h1, hl', hr', fun p p' he u => ?_⟩
  induction u using h.induction_right with
  | h1 => simp
  | hl g x ih => rw [← mul_assoc p, ← mul_assoc p', hl', hl', ih]
  | hr g y ih =>
    rw [← mul_assoc p, ← mul_assoc p', hr', hr', ih]
    simp only [map_mul, he, mul_assoc]

include hl hr in
theorem IsAmalgam.exists_normalized_section (h : IsAmalgam l r a b)
    (k : G → ℤ) (hk : ∀ g n, k (g * l a ^ (n : ℤ)) = k g + n)
    (c : G → FreeGroup G) (hc : ∀ g, k g = 0 → c g = 1)
    (f : P → FreeGroup G) (hf : f 1 = 1)
    (hx : ∀ p x, f (p * i x) = f p)
    (hy : ∀ p y, f (p * j y) = f p * c (q p) * (c (q (p * j y)))⁻¹) :
    let d := fun g => i a ^ (-k g) * j b ^ k g
    ∃ s : G → P, s 1 = 1 ∧ (∀ g x, s (g * l x) = s g * i x) ∧
      (∀ g y, s (g * r y) * d (g * r y) = s g * d g * j y) ∧
      (∀ g, q (s g) = g) ∧ ∀ g, f (s g) = 1 := by
  intro d
  have hd (g) : d (g * l a) = (i a)⁻¹ * d g * j b := by
    have hh : k (g * l a) = k g + 1 := by simpa using hk g 1
    unfold d
    rw [hh, neg_add_rev, zpow_add, zpow_neg _ 1, zpow_one, zpow_add, zpow_one]
    simp only [mul_assoc]
  obtain ⟨s, h1, hs, ht⟩ := h.exists_section i j d hd
  have hq (g) : q (d g) = 1 := by
    unfold d
    rw [map_mul, map_zpow, map_zpow, hl, hr, h.eq, zpow_neg, inv_mul_cancel]
  have he (g) : q (s g) = g := by
    induction g using h.induction_right with
    | h1 => rw [h1, map_one]
    | hl g x ih => rw [hs, map_mul, ih, hl]
    | hr g y ih =>
      have hh := congrArg q (ht g y)
      simpa only [map_mul, hq, ih, hr, mul_one] using hh
  have hv (g) : f (s g * d g) = f (s g) * (c g)⁻¹ := by
    unfold d
    rw [← mul_assoc, ← map_zpow, ← map_zpow, hy, hx]
    have hz : q (s g * i (a ^ (-k g))) = g * l a ^ (-k g) := by
      rw [map_mul, he, hl, map_zpow]
    rw [map_mul q _ (j _), hz, hr, map_zpow, ← h.eq, zpow_neg, inv_mul_cancel_right,
      ← zpow_neg, hc _ (by rw [hk, add_neg_cancel]), mul_one]
  refine ⟨s, h1, hs, ht, he, fun g => ?_⟩
  induction g using h.induction_right with
  | h1 => rw [h1, hf]
  | hl g x ih => rw [hs, hx, ih]
  | hr g y ih =>
    have hh := congrArg f (ht g y)
    rw [hv, hy, hv, map_mul q _ (j y), map_mul q _ (d g), he, hq, hr, mul_one,
      inv_mul_cancel_right, ih] at hh
    exact mul_right_cancel hh

end B0192
