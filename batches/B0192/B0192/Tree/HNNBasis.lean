module

public import B0192.Tree.HNNGenerators

public section

namespace B0192.IsHNN

universe u

variable {A P : Type u} [Group A] [Group P] {i : A →* P} {s : P} {a b : A}

theorem exists_conjugate_basis (h : IsHNN i s (fun _ _ => False))
    (hA : IsLocallyIndicable A) (ha : a ≠ 1) (hb : b ≠ 1) :
    let w := conjugacyRelator i s a b
    let N := Subgroup.normalClosure {w}
    let q := QuotientGroup.mk' N
    ∃ (r : (P ⧸ N) → P) (e : FreeGroup (P ⧸ N) ≃* N), (∀ g, q (r g) = g) ∧
      ∀ g, (e (FreeGroup.of g)).val = r g * w * (r g)⁻¹ := by
  intro w N q
  let G := P ⧸ N
  have hh := h.quotient a b
  have hi : Function.Injective (q.comp i) := hh.injective hA ha hb
  have hz : Function.Injective (zpowersHom G (q (i a))) := by
    intro x y he
    apply injective_zpowersHom_of_locallyIndicable hA ha
    apply hi
    change (q.comp i) (a ^ x.toAdd) = (q.comp i) (a ^ y.toAdd)
    rw [map_zpow, map_zpow]
    exact he
  obtain ⟨k, hk⟩ := exists_cyclic_coordinate hz
  obtain ⟨c, hc, hc'⟩ := exists_cyclic_difference k hk FreeGroup.of
  obtain ⟨f, hf, hx, ht, hm⟩ := h.exists_coordinates q c
  obtain ⟨r, hr, hl, hs, he, hv⟩ := hh.exists_normalized_section q k hk c hc f hf hx ht
  have hw : q w = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  let u (g : G) := r g * w * (r g)⁻¹
  have hu (g) : u g ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    change q (r g * w * (r g)⁻¹) = 1
    rw [map_mul, map_mul, hw, mul_one, map_inv, mul_inv_cancel]
  let e := FreeGroup.lift fun g => (⟨u g, hu g⟩ : N)
  have he' (g) : (e (FreeGroup.of g)).val = u g := FreeGroup.lift_apply_of
  have hfg (g) : f (u g) = FreeGroup.of g := by
    have hg : q (r g * w) = q (r g) := by rw [map_mul, hw, mul_one]
    have hd : f (r g * w) = FreeGroup.of g := by
      apply mul_right_cancel (b := c (q (r g * w)))
      rw [← ht, hg, he]
      unfold w conjugacyRelator
      rw [← mul_assoc, inv_mul_cancel_right, ← mul_assoc, ← map_inv, hx, ← mul_assoc, ht,
        hx, map_mul, he, hc', hv, one_mul]
    change f (r g * w * (r g)⁻¹) = _
    rw [hm _ _ hg, hd, hv, mul_inv_cancel, hf, inv_one, mul_one, mul_one]
  let j : N →* FreeGroup G :=
    { toFun := fun n => f n.val
      map_one' := hf
      map_mul' := fun x y => by
        have hq : q x.val = q 1 := (QuotientGroup.eq_one_iff _).mpr x.2 |>.trans (map_one q).symm
        rw [Subgroup.coe_mul, hm _ _ hq, hf, inv_one, mul_one, one_mul] }
  have hj : j.comp e = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun g => by
    change f (e (FreeGroup.of g)).val = FreeGroup.of g
    rw [he', hfg]
  have hinj : Function.Injective e := Function.LeftInverse.injective
    (g := j) (fun x => DFunLike.congr_fun hj x)
  have hsurj : Function.Surjective e := by
    have hz' (g) : ∃ n : ℤ, r (g * q (i a) ^ n * q s) = r (g * q (i a) ^ n) * s :=
      ⟨-k g, by rw [hs]; dsimp only; rw [hk, add_neg_cancel]; simp⟩
    have hle := h.mem_conjugate_span q (a := a) (b := b) (hh.eq a b ⟨rfl, rfl⟩)
      r hr hl hz' (N.subtype.comp e).range (fun g => ⟨FreeGroup.of g, he' g⟩)
    rw [QuotientGroup.ker_mk'] at hle
    intro x
    obtain ⟨y, hy⟩ := hle x.2
    exact ⟨y, Subtype.ext hy⟩
  exact ⟨r, MulEquiv.ofBijective e ⟨hinj, hsurj⟩, he, he'⟩

end B0192.IsHNN
