module

public import B0192.Tree.HNNKernel
public import B0192.Tree.FreeAction

public section

namespace B0192.IsHNN

universe u

variable {A G : Type u} [Group A] [Group G] {l : A →* G} {t : G}

theorem exists_kernel_basis [IsFreeGroup A] (h : IsHNN l t (fun _ _ => False))
    (χ : G →* Multiplicative ℤ) (hl : ∀ a, χ (l a) = 1) (ht : χ t = Multiplicative.ofAdd 1) :
    ∃ e : FreeGroup (ℤ × IsFreeGroup.Generators A) ≃* χ.ker,
      ∀ i a, (e (FreeGroup.of (i, a))).val = t ^ i * l (IsFreeGroup.of a) * (t ^ i)⁻¹ := by
  let I := IsFreeGroup.Generators A
  let D := FreeGroup (ℤ × I)
  let c (i : ℤ) := IsFreeGroup.lift fun a : I => FreeGroup.of (i, a)
  obtain ⟨q, hq⟩ := h.lift_kernel χ hl ht c (by simp)
  have hm (i : ℤ) (a : A) : t ^ i * l a * (t ^ i)⁻¹ ∈ χ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, hl, mul_one, map_inv, mul_inv_cancel]
  let e : D →* χ.ker := FreeGroup.lift fun x =>
    ⟨_, hm x.1 (IsFreeGroup.of x.2)⟩
  have he (i : ℤ) (a : I) :
      (e (FreeGroup.of (i, a))).val = t ^ i * l (IsFreeGroup.of a) * (t ^ i)⁻¹ :=
    FreeGroup.lift_apply_of
  have hf : q.comp e = MonoidHom.id D := by
    apply FreeGroup.ext_hom
    rintro ⟨i, a⟩
    rw [MonoidHom.comp_apply, hq i _ _ (he i a), MonoidHom.id_apply]
    exact IsFreeGroup.lift_of _ _
  have hi : Function.Injective e :=
    Function.LeftInverse.injective (g := q) (fun x => DFunLike.congr_fun hf x)
  let L := (χ.ker.subtype.comp e).range
  have hle : χ.ker ≤ L := by
    apply h.ker_le_of_conjugates χ hl ht
    intro i a
    change MulAut.conj (t ^ i) (l a) ∈ L
    induction a using freeGroup_induction with
    | h₁ => rw [map_one, map_one]; exact one_mem _
    | hg x => exact ⟨FreeGroup.of (i, x), he i x⟩
    | hi x hx => rw [map_inv, map_inv]; exact inv_mem hx
    | hm x y hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy
  have hs : Function.Surjective e := by
    intro x
    obtain ⟨y, hy⟩ := hle x.2
    exact ⟨y, Subtype.ext hy⟩
  exact ⟨MulEquiv.ofBijective e ⟨hi, hs⟩, he⟩

end B0192.IsHNN
