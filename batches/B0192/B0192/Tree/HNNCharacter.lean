module

public import B0192.Tree.HNN

@[expose] public section

namespace B0192.IsHNN

universe u

variable {A G D : Type u} [Group A] [Group G] [Group D] {l : A →* G} {t : G}
  {R : A → A → Prop} (h : IsHNN l t R)

include h in
theorem exists_character :
    ∃ χ : G →* Multiplicative ℤ, (∀ a, χ (l a) = 1) ∧ χ t = Multiplicative.ofAdd 1 ∧
      Function.Surjective χ := by
  let F := FreeGroup (ULift.{u} Unit)
  let z : F := FreeGroup.of (ULift.up ())
  let d : F →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  obtain ⟨p, hp, hs⟩ := h.lift F 1 z (by simp)
  let χ := d.comp p
  have hl (a : A) : χ (l a) = 1 := by rw [MonoidHom.comp_apply, hp]; exact map_one d
  have ht : χ t = Multiplicative.ofAdd 1 := by
    rw [MonoidHom.comp_apply, hs]
    exact FreeGroup.lift_apply_of
  refine ⟨χ, hl, ht, fun x => ⟨t ^ x.toAdd, ?_⟩⟩
  rw [map_zpow, ht, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

variable (χ : G →* Multiplicative ℤ) (hl : ∀ a, χ (l a) = 1)
  (ht : χ t = Multiplicative.ofAdd 1)

include h hl ht in
theorem ker_le_of_conjugates (L : Subgroup G)
    (hm : ∀ (i : ℤ) (a : A), t ^ i * l a * (t ^ i)⁻¹ ∈ L) : χ.ker ≤ L := by
  have hh (g : G) : g * (t ^ (χ g).toAdd)⁻¹ ∈ L := by
    induction g using h.induction with
    | _h1 => simp
    | _hl g a ih =>
      rw [map_mul, hl, mul_one]
      simpa only [mul_assoc, inv_mul_cancel_left] using L.mul_mem ih (hm (χ g).toAdd a)
    | _ht g ih =>
      rw [map_mul, ht, toAdd_mul, toAdd_ofAdd, zpow_add, zpow_one, mul_inv_rev,
        mul_assoc, mul_inv_cancel_left]
      exact ih
    | _hi g ih =>
      rw [map_mul, map_inv, ht, toAdd_mul, toAdd_inv, toAdd_ofAdd, zpow_add, zpow_neg,
        zpow_one, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      exact ih
  intro g hg
  simpa only [MonoidHom.mem_ker.mp hg, toAdd_one, zpow_zero, inv_one, mul_one] using hh g

def coordinateAction (c : ℤ → A →* D) : A →* Equiv.Perm (ℤ → D) where
  toFun a :=
    { toFun := fun f i => c i a * f i
      invFun := fun f i => (c i a)⁻¹ * f i
      left_inv := fun f => funext fun _ => inv_mul_cancel_left _ _
      right_inv := fun f => funext fun _ => mul_inv_cancel_left _ _ }
  map_one' := by
    apply Equiv.ext
    intro f
    funext i
    simp
  map_mul' := by
    intro a b
    apply Equiv.ext
    intro f
    funext i
    simp [mul_assoc]

def shift : Equiv.Perm (ℤ → D) where
  toFun f i := f (i + 1)
  invFun f i := f (i - 1)
  left_inv f := funext fun i => by simp
  right_inv f := funext fun i => by simp

omit [Group D] in
theorem shift_zpow (i : ℤ) (f : ℤ → D) (j : ℤ) : (shift ^ i) f j = f (j + i) := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
    change f (j + i + 1) = _
    rw [add_assoc]
  | pred i ih =>
    rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, ih]
    change f (j + -(i : ℤ) - 1) = _
    rw [add_sub_assoc]

end B0192.IsHNN
