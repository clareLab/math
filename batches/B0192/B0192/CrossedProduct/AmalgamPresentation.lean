module

public import B0192.CrossedProduct.AmalgamBasis

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B G P : Type u} [Group A] [Group B] [Group G] [Group P]
  {l : A →* G} {r : B →* G} {a : A} {b : B}
  {i : A →* P} {j : B →* P}

theorem IsAmalgam.quotient (h : IsAmalgam i j 1 1) (a : A) (b : B) :
    let q := QuotientGroup.mk' (Subgroup.normalClosure {i a * (j b)⁻¹})
    IsAmalgam (q.comp i) (q.comp j) a b := by
  intro q
  constructor
  · have hh : q (i a * (j b)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
    rw [map_mul, map_inv, mul_inv_eq_one] at hh
    exact hh
  · intro S hl hr hm g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    exact h.induction (S ∘ q) hl hr (fun x y hx hy => by
      change S (q (x * y))
      rw [map_mul]
      exact hm _ _ hx hy) x
  · intro H _ p r he
    obtain ⟨f, hf, hg⟩ := h.lift H p r (by simp)
    have hk : Subgroup.normalClosure {i a * (j b)⁻¹} ≤ f.ker := by
      apply Subgroup.normalClosure_le_normal
      rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv,
        hf, hg, he, mul_inv_cancel]
    exact ⟨QuotientGroup.lift _ f hk, hf, hg⟩

theorem IsAmalgam.injective (h : IsAmalgam l r a b)
    (ha : IsLocallyIndicable A) (hb : IsLocallyIndicable B) (ha' : a ≠ 1) (hb' : b ≠ 1) :
    Function.Injective l ∧ Function.Injective r := by
  let L := (amalgamMap a b).comp inl
  let R := (amalgamMap a b).comp inr
  obtain ⟨t, ht, ht'⟩ := h.lift _ L R (isAmalgam_quotient a b).eq
  obtain ⟨hl, hr⟩ := injective_amalgamMap ha hb ha' hb'
  exact ⟨fun x y h => hl ((ht x).symm.trans ((congrArg t h).trans (ht y))),
    fun x y h => hr ((ht' x).symm.trans ((congrArg t h).trans (ht' y)))⟩

theorem IsAmalgam.exists_basis_of_locallyIndicable (h : IsAmalgam i j 1 1)
    (ha : IsLocallyIndicable A) (hb : IsLocallyIndicable B) (ha' : a ≠ 1) (hb' : b ≠ 1) :
    let N := Subgroup.normalClosure {i a * (j b)⁻¹}
    let q := QuotientGroup.mk' N
    ∃ (s : (P ⧸ N) → P) (e : FreeGroup (P ⧸ N) ≃* N), (∀ g, q (s g) = g) ∧
      ∀ g, (e (FreeGroup.of g)).val = s g * (i a * (j b)⁻¹) * (s g)⁻¹ := by
  intro N q
  have hh := h.quotient a b
  have hl := (hh.injective ha hb ha' hb').1
  apply hh.exists_conjugate_basis (q := q) (fun _ => rfl) (fun _ => rfl) h _
    N (QuotientGroup.ker_mk' _)
  intro x y he
  apply injective_zpowersHom_of_locallyIndicable ha ha'
  apply hl
  change (q.comp i) (a ^ x.toAdd) = (q.comp i) (a ^ y.toAdd)
  rw [map_zpow, map_zpow]
  exact he

end B0192
