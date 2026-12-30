module

public import B0192.Tree.HNNPresentation
public import B0192.CrossedProduct.CyclicTransversal

public section

namespace B0192.IsHNN

universe u

variable {A G P : Type u} [Group A] [Group G] [Group P]
  {i : A →* P} {s : P} (q : P →* G)

theorem exists_coordinates (h : IsHNN i s (fun _ _ => False)) (c : G → FreeGroup G) :
    ∃ f : P → FreeGroup G, f 1 = 1 ∧ (∀ p a, f (p * i a) = f p) ∧
      (∀ p, f (p * s) = f p * c (q p)) ∧
      ∀ p p', q p = q p' → ∀ u, f (p * u) = f p * (f p')⁻¹ * f (p' * u) := by
  obtain ⟨f, h1, hx, ht⟩ := h.exists_section (1 : A →* FreeGroup G) (c ∘ q) (by simp)
  have hl (p a) : f (p * i a) = f p := by simpa using hx p a
  have hs (p) : f (p * s) = f p * c (q p) := ht p
  have hi (p) : f (p * s⁻¹) = f p * (c (q (p * s⁻¹)))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← hs, inv_mul_cancel_right]
  refine ⟨f, h1, hl, hs, fun p p' he u => ?_⟩
  induction u using h.induction with
  | _h1 => simp
  | _hl g a ih => rw [← mul_assoc p, ← mul_assoc p', hl, hl, ih]
  | _ht g ih =>
    rw [← mul_assoc p, ← mul_assoc p', hs, hs, ih]
    simp only [map_mul, he, mul_assoc]
  | _hi g ih =>
    rw [← mul_assoc p, ← mul_assoc p', hi, hi, ih]
    simp only [map_mul, he, mul_assoc]

theorem exists_normalized_section {a b : A}
    (h : IsHNN (q.comp i) (q s) (fun x y => x = a ∧ y = b))
    (k : G → ℤ) (hk : ∀ g n, k (g * q (i a) ^ (n : ℤ)) = k g + n)
    (c : G → FreeGroup G) (hc : ∀ g, k g = 0 → c g = 1)
    (f : P → FreeGroup G) (hf : f 1 = 1)
    (hx : ∀ p x, f (p * i x) = f p)
    (ht : ∀ p, f (p * s) = f p * c (q p)) :
    let d := fun g => i a ^ (-k g) * s * i b ^ k g
    ∃ r : G → P, r 1 = 1 ∧ (∀ g x, r (g * q (i x)) = r g * i x) ∧
      (∀ g, r (g * q s) = r g * d g) ∧ (∀ g, q (r g) = g) ∧ ∀ g, f (r g) = 1 := by
  intro d
  have hd (g) : i a * d (g * q (i a)) = d g * i b := by
    have hh : k (g * q (i a)) = k g + 1 := by simpa using hk g 1
    unfold d
    rw [hh, neg_add_rev, zpow_add, zpow_neg _ 1, zpow_one, zpow_add, zpow_one]
    simp [mul_assoc]
  obtain ⟨r, hr, hl, hs⟩ := h.exists_section i d (by rintro g _ _ ⟨rfl, rfl⟩; exact hd g)
  have he : q (i a) * q s = q s * q (i b) := h.eq a b ⟨rfl, rfl⟩
  have hq (g) : q (d g) = q s := by
    have ht' : q (i a) = MulAut.conj (q s) (q (i b)) := by
      change _ = q s * q (i b) * (q s)⁻¹
      rw [← he, mul_inv_cancel_right]
    unfold d
    rw [map_mul, map_mul, map_zpow, map_zpow, ht', ← map_zpow, MulAut.conj_apply]
    simp [mul_assoc]
  have hqr (g) : q (r g) = g := by
    induction g using h.induction with
    | _h1 => rw [hr, map_one]
    | _hl g x ih => rw [hl, map_mul, ih]; rfl
    | _ht g ih => rw [hs, map_mul, ih, hq]
    | _hi g ih =>
      have hh := congrArg q (hs (g * (q s)⁻¹))
      rw [inv_mul_cancel_right, ih, map_mul, hq] at hh
      exact eq_mul_inv_iff_mul_eq.mpr hh.symm
  have hv (g) : f (r (g * q s)) = f (r g) := by
    rw [hs]
    unfold d
    rw [← mul_assoc, ← map_zpow i b, hx, ← mul_assoc, ht, ← map_zpow i a, hx,
      map_mul, hqr, map_zpow, map_zpow, hc _ (by rw [hk, add_neg_cancel]), mul_one]
  refine ⟨r, hr, hl, hs, hqr, fun g => ?_⟩
  induction g using h.induction with
  | _h1 => rw [hr, hf]
  | _hl g x ih => rw [hl, hx, ih]
  | _ht g ih => rw [hv, ih]
  | _hi g ih =>
    have hh := hv (g * (q s)⁻¹)
    rwa [inv_mul_cancel_right, ih, eq_comm] at hh

end B0192.IsHNN
