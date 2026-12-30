module

public import B0192.CrossedProduct.TorsionFreePower

public section

namespace B0192

universe u

variable {ι P : Type u} [Group P]

theorem hereditarily_embeddable_power_subgroup_iff {w : P} {n : ℕ} (hn : 0 < n)
    (e : FreeGroup ι ≃* Subgroup.normalClosure {w})
    (h₁ : ∀ i, IsConj w (e (FreeGroup.of i)).val)
    (h₂ : ∀ g : P, ∃ (i : ι) (x : Subgroup.normalClosure {w}),
      g * w * g⁻¹ = (x * e (FreeGroup.of i) * x⁻¹).val)
    (hg : IsHereditarilyHughesFreeEmbeddable (P ⧸ Subgroup.normalClosure {w}))
    (H : Subgroup (P ⧸ Subgroup.normalClosure {w ^ n})) :
    IsHereditarilyHughesFreeEmbeddable H ↔ IsTorsionFreeGroup H := by
  constructor
  · intro h
    exact isTorsionFreeGroup_of_locallyIndicable
      (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (h ⊤)).1
  intro ht
  let R := Subgroup.normalClosure {w ^ n}
  let N := Subgroup.normalClosure {w}
  let p := QuotientGroup.mk' R
  let f := p.comp N.subtype
  have hr : R ≤ (QuotientGroup.mk' N).ker := by
    rw [QuotientGroup.ker_mk']
    apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr (N.pow_mem
      (Subgroup.subset_normalClosure (Set.mem_singleton w)) n)
  let π := QuotientGroup.lift R (QuotientGroup.mk' N) hr
  let b := π.comp H.subtype
  have hm (x : b.ker) : x.val.val ∈ f.range := by
    have hx : π x.val.val = 1 := x.2
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective x.val.val
    rw [← hy] at hx
    exact ⟨⟨y, (QuotientGroup.eq_one_iff y).mp hx⟩, hy⟩
  let k := (H.subtype.comp b.ker.subtype).codRestrict f.range hm
  have hi : Function.Injective k := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : f.range => z.val) h))
  let j := MonoidHom.ofInjective hi
  have hu := isTorsionFreeGroup_of_injective b.ker.subtype b.ker.subtype_injective ht
  have hv := hereditarily_embeddable_of_cyclic_factors hn p (QuotientGroup.ker_mk' R)
    e h₁ h₂ k.range (isTorsionFreeGroup_of_mulEquiv j hu)
  exact isHereditarilyHughesFreeEmbeddable_of_ker b
    (isHereditarilyHughesFreeEmbeddable_of_mulEquiv j.symm hv) hg

end B0192
