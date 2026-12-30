module

public import B0192.Tree.HNNCharacter

public section

namespace B0192.IsHNN

universe u

variable {A G D : Type u} [Group A] [Group G] [Group D] {l : A →* G} {t : G}
  {R : A → A → Prop} (h : IsHNN l t R) (χ : G →* Multiplicative ℤ)
  (hl : ∀ a, χ (l a) = 1) (ht : χ t = Multiplicative.ofAdd 1)

include h hl ht

theorem lift_kernel (c : ℤ → A →* D) (hc : ∀ i a b, R a b → c i a = c (i + 1) b) :
    ∃ q : χ.ker →* D, ∀ (i : ℤ) (a : A) (x : χ.ker),
      x.val = t ^ i * l a * (t ^ i)⁻¹ → q x = c i a := by
  let L := coordinateAction c
  let T : Equiv.Perm (ℤ → D) := shift
  have he (a b) (hab : R a b) : L a * T = T * L b := by
    apply Equiv.ext
    intro f
    funext i
    change c i a * f (i + 1) = c (i + 1) b * f (i + 1)
    rw [hc _ _ _ hab]
  obtain ⟨p, hp, hs⟩ := h.lift _ L T he
  have hh (g : G) (f : ℤ → D) : p g f 0 = p g 1 0 * f (χ g).toAdd := by
    induction g using h.induction generalizing f with
    | _h1 => simp
    | _hl g a ih =>
      rw [map_mul, map_mul, hl, mul_one, hp, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        ih, ih (L a 1)]
      change _ * (c _ a * _) = _ * (c _ a * 1) * _
      rw [mul_one, mul_assoc]
    | _ht g ih =>
      rw [map_mul, map_mul, ht, hs, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        ih, ih (T 1), toAdd_mul, toAdd_ofAdd]
      change _ * f _ = _ * 1 * _
      rw [mul_one]
    | _hi g ih =>
      rw [map_mul, map_mul, map_inv, map_inv, ht, hs, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, ih, ih (T⁻¹ 1), toAdd_mul, toAdd_inv, toAdd_ofAdd]
      change _ * f ((χ g).toAdd - 1) = _ * 1 * _
      rw [mul_one, sub_eq_add_neg]
  let q : χ.ker →* D :=
    { toFun := fun x => p x.val 1 0
      map_one' := by simp
      map_mul' := fun x y => by
        rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, hh, MonoidHom.mem_ker.mp x.2,
          toAdd_one] }
  refine ⟨q, fun i a x hx => ?_⟩
  change p x.val 1 0 = _
  rw [hx, map_mul, map_mul, map_inv, map_zpow, hp, hs, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, ← zpow_neg]
  unfold T
  rw [shift_zpow, zero_add]
  change c i a * (shift ^ (-i)) (1 : ℤ → D) i = _
  rw [shift_zpow]
  exact mul_one _

theorem kernel_universal_property (c : ℤ → A →* D) (hc : ∀ i a b, R a b → c i a = c (i + 1) b) :
    ∃! q : χ.ker →* D, ∀ (i : ℤ) (a : A) (x : χ.ker),
      x.val = t ^ i * l a * (t ^ i)⁻¹ → q x = c i a := by
  obtain ⟨q, hq⟩ := h.lift_kernel χ hl ht c hc
  refine ⟨q, hq, fun f hf => ?_⟩
  let E := f.eqLocus q
  have hle : χ.ker ≤ E.map χ.ker.subtype := by
    apply h.ker_le_of_conjugates χ hl ht
    intro i a
    have hm : t ^ i * l a * (t ^ i)⁻¹ ∈ χ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, hl, mul_one, map_inv, mul_inv_cancel]
    let x : χ.ker := ⟨_, hm⟩
    exact ⟨x, (hf i a x rfl).trans (hq i a x rfl).symm, rfl⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨y, hy, he⟩ := hle x.2
  obtain rfl : y = x := Subtype.ext he
  exact hy

end B0192.IsHNN
