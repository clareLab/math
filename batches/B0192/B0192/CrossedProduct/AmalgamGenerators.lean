module

public import B0192.CrossedProduct.AmalgamCoordinates

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B G P : Type u} [Group A] [Group B] [Group G] [Group P]
  {l : A →* G} {r : B →* G} {a : A} {b : B}
  {i : A →* P} {j : B →* P} {q : P →* G} (hl : ∀ x, q (i x) = l x)
  (hr : ∀ y, q (j y) = r y)

theorem mem_of_mul_zpow_iff (z : G) (p : G → Prop) (h : ∀ g, p (g * z) ↔ p g)
    (g : G) (n : ℤ) : p (g * z ^ n) ↔ p g := by
  induction n with
  | zero => simp
  | succ i ih => rw [zpow_add, zpow_one, ← mul_assoc, h, ih]
  | pred i ih =>
    rw [zpow_sub, zpow_one, ← mul_assoc, ← h (_ * z⁻¹), inv_mul_cancel_right, ih]

include hl hr in
theorem IsAmalgam.mem_conjugate_span (h : IsAmalgam i j 1 1)
    (s d : G → P) (h1 : s 1 = 1) (hs : ∀ g x, s (g * l x) = s g * i x)
    (ht : ∀ g y, s (g * r y) * d (g * r y) = s g * d g * j y)
    (hd : ∀ g, d (g * l a) = (i a)⁻¹ * d g * j b)
    (hz : ∀ g, ∃ n : ℤ, d (g * l a ^ n) = 1)
    (L : Subgroup P) (hm : ∀ g, s g * (i a * (j b)⁻¹) * (s g)⁻¹ ∈ L) :
    q.ker ≤ L := by
  let D (g : G) := s g * (d g)⁻¹ * (s g)⁻¹
  have he (g) : D (g * l a) = s g * (i a * (j b)⁻¹) * (s g)⁻¹ * D g := by
    unfold D
    rw [hs, hd]
    simp [mul_assoc]
  have hD (g) : D g ∈ L := by
    obtain ⟨n, hn⟩ := hz g
    apply (mem_of_mul_zpow_iff (l a) (fun x => D x ∈ L) _ g n).mp
    · simp [D, hn]
    intro x
    rw [he]
    exact ⟨fun h => by simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem (hm x)) h,
      L.mul_mem (hm x)⟩
  have hv (p : P) : p * (s (q p))⁻¹ ∈ L := by
    induction p using h.induction_right with
    | h1 => simp [h1]
    | hl p x ih => rw [map_mul, hl, hs, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]; exact ih
    | hr p y ih =>
      rw [map_mul, hr]
      let g := q p
      have hh := L.mul_mem (L.mul_mem ih (hD g)) (L.inv_mem (hD (g * r y)))
      have eq : j y = (d g)⁻¹ * (s g)⁻¹ * (s (g * r y) * d (g * r y)) := by
        rw [ht]
        simp [mul_assoc]
      rw [eq]
      simpa only [D, g, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left,
        mul_inv_cancel_left] using hh
  intro p hp
  simpa only [MonoidHom.mem_ker.mp hp, h1, inv_one, mul_one] using hv p

end B0192
