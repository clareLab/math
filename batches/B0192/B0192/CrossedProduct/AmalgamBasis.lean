module

public import B0192.CrossedProduct.AmalgamGenerators
public import B0192.GraphRing.FreeProduct

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B G P : Type u} [Group A] [Group B] [Group G] [Group P]
  {l : A →* G} {r : B →* G} {a : A} {b : B}
  {i : A →* P} {j : B →* P} {q : P →* G} (hl : ∀ x, q (i x) = l x)
  (hr : ∀ y, q (j y) = r y)

include hl hr in
theorem IsAmalgam.exists_conjugate_basis (h : IsAmalgam l r a b)
    (h₀ : IsAmalgam i j 1 1) (hz : Function.Injective (zpowersHom G (l a)))
    (N : Subgroup P) (hN : q.ker = N) :
    ∃ (s : G → P) (e : FreeGroup G ≃* N), (∀ g, q (s g) = g) ∧
      ∀ g, (e (FreeGroup.of g)).val = s g * (i a * (j b)⁻¹) * (s g)⁻¹ := by
  obtain ⟨k, hk⟩ := exists_cyclic_coordinate hz
  obtain ⟨c, hc, hc'⟩ := exists_cyclic_difference k hk FreeGroup.of
  obtain ⟨f, hf, hx, hy, hm⟩ := h₀.exists_coordinates q c
  obtain ⟨s, h1, hs, ht, he, hv⟩ := h.exists_normalized_section hl hr k hk c hc f hf hx hy
  let w := i a * (j b)⁻¹
  have hw : q w = 1 := by
    unfold w
    rw [map_mul, map_inv, hl, hr, h.eq, mul_inv_cancel]
  let u (g : G) := s g * w * (s g)⁻¹
  have hu (g) : u g ∈ N := by
    rw [← hN, MonoidHom.mem_ker]
    unfold u
    rw [map_mul, map_mul, hw, mul_one, map_inv, mul_inv_cancel]
  let e := FreeGroup.lift fun g => (⟨u g, hu g⟩ : N)
  have he' (g) : (e (FreeGroup.of g)).val = u g := FreeGroup.lift_apply_of
  have hfg (g) : f (u g) = FreeGroup.of g := by
    have hg : q (s g * w) = q (s g) := by rw [map_mul, hw, mul_one]
    have hd : f (s g * w) = FreeGroup.of g := by
      unfold w
      rw [← mul_assoc, ← map_inv, hy, hx, hv, map_mul, he, hl, hc']
      have ht' : q (s g * i a * j b⁻¹) = g := by
        rw [map_mul, map_mul, he, hl, hr, map_inv, h.eq, mul_inv_cancel_right]
      rw [ht', one_mul, mul_inv_cancel_right]
    change f (s g * w * (s g)⁻¹) = _
    rw [hm _ _ hg, hd, hv, mul_inv_cancel, hf, inv_one, mul_one, mul_one]
  have hleft (x) : f (e x).val = x := by
    induction x with
    | one => rw [map_one]; exact hf
    | of g => rw [he', hfg]
    | inv_of g _ =>
      have hq : q (u g) = q 1 := by
        rw [map_one, ← MonoidHom.mem_ker, hN]
        exact hu g
      have hh := hm _ _ hq (u g)⁻¹
      rw [mul_inv_cancel, hf, one_mul, hfg, inv_one, mul_one] at hh
      rw [map_inv, Subgroup.coe_inv, he']
      exact eq_inv_of_mul_eq_one_right hh.symm
    | mul x y hx hy =>
      have hq : q (e x).val = q 1 := by
        rw [map_one, ← MonoidHom.mem_ker, hN]
        exact (e x).2
      rw [map_mul, Subgroup.coe_mul, hm _ _ hq, hx, hf, inv_one, mul_one, one_mul, hy]
  have hsurj : Function.Surjective e := by
    let d (g) := i a ^ (-k g) * j b ^ k g
    have hd (g) : d (g * l a) = (i a)⁻¹ * d g * j b := by
      have hh : k (g * l a) = k g + 1 := by simpa using hk g 1
      unfold d
      rw [hh, neg_add_rev, zpow_add, zpow_neg _ 1, zpow_one, zpow_add, zpow_one]
      simp only [mul_assoc]
    have hz' (g) : ∃ n : ℤ, d (g * l a ^ n) = 1 :=
      ⟨-k g, by unfold d; rw [hk, add_neg_cancel]; simp⟩
    have hle := h₀.mem_conjugate_span hl hr s d h1 hs ht hd hz' (N.subtype.comp e).range
      (fun g => ⟨FreeGroup.of g, he' g⟩)
    rw [hN] at hle
    intro x
    obtain ⟨y, hy⟩ := hle x.2
    exact ⟨y, Subtype.ext hy⟩
  have hi : Function.Injective e := Function.LeftInverse.injective
    (g := fun n : N => f n.val) hleft
  exact ⟨s, MulEquiv.ofBijective e ⟨hi, hsurj⟩, he, he'⟩

end B0192
