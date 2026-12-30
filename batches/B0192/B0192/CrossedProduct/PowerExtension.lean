module

public import B0192.CrossedProduct.ExtensionClosure
public import B0192.GraphRing.FreeQuotient
public import B0192.Tree.PowerRelation
public import B0192.Tree.RootOrder

public section

namespace B0192

universe u

variable {ι P : Type u} [Group P] {Q : Type} [Group Q]

theorem hereditarily_embeddable_power_kernel {w : P} {n : ℕ}
    (e : FreeGroup ι ≃* Subgroup.normalClosure {w})
    (h₁ : ∀ i, IsConj w (e (FreeGroup.of i)).val)
    (h₂ : ∀ g : P, ∃ (i : ι) (x : Subgroup.normalClosure {w}),
      g * w * g⁻¹ = (x * e (FreeGroup.of i) * x⁻¹).val)
    (hg : IsHereditarilyHughesFreeEmbeddable (P ⧸ Subgroup.normalClosure {w}))
    (q : (P ⧸ Subgroup.normalClosure {w ^ n}) →* Q)
    (hq : orderOf (q (QuotientGroup.mk w)) = n) :
    IsHereditarilyHughesFreeEmbeddable q.ker := by
  let R := Subgroup.normalClosure {w ^ n}
  let N := Subgroup.normalClosure {w}
  let p := QuotientGroup.mk' R
  let f := p.comp N.subtype
  let t := q.comp f.range.subtype
  obtain ⟨j, hj⟩ := exists_embedding_power_relation_kernel p (QuotientGroup.ker_mk' R)
    e h₁ h₂ q hq
  have hr : R ≤ (QuotientGroup.mk' N).ker := by
    rw [QuotientGroup.ker_mk']
    apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr (N.pow_mem
      (Subgroup.subset_normalClosure (Set.mem_singleton w)) n)
  let π := QuotientGroup.lift R (QuotientGroup.mk' N) hr
  let b := π.comp q.ker.subtype
  have hm (x : b.ker) : x.val.val ∈ f.range := by
    have hx : π x.val.val = 1 := x.2
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective x.val.val
    rw [← hy] at hx
    exact ⟨⟨y, (QuotientGroup.eq_one_iff y).mp hx⟩, hy⟩
  let k := (q.ker.subtype.comp b.ker.subtype).codRestrict f.range hm
  let a := k.codRestrict t.ker fun x => x.val.2
  have ha : Function.Injective a := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : t.ker => z.val.val) h))
  apply isHereditarilyHughesFreeEmbeddable_of_ker b _ hg
  exact isHereditarilyHughesFreeEmbeddable_of_injective (j.comp a) (hj.comp ha)
    (isHereditarilyHughesFreeEmbeddable_freeGroup _)

theorem exists_hereditarily_embeddable_power_kernel {α : Type u} {w : FreeGroup α}
    (hw : w ≠ 1) {n : ℕ} (hn : 0 < n)
    (e : FreeGroup ι ≃* Subgroup.normalClosure {w})
    (h₁ : ∀ i, IsConj w (e (FreeGroup.of i)).val)
    (h₂ : ∀ g : FreeGroup α, ∃ (i : ι) (x : Subgroup.normalClosure {w}),
      g * w * g⁻¹ = (x * e (FreeGroup.of i) * x⁻¹).val)
    (hg : IsHereditarilyHughesFreeEmbeddable (FreeGroup α ⧸ Subgroup.normalClosure {w})) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F)
      (q : (FreeGroup α ⧸ Subgroup.normalClosure {w ^ n}) →* F),
      Function.Surjective q ∧ orderOf (q (QuotientGroup.mk w)) = n ∧
        IsHereditarilyHughesFreeEmbeddable q.ker := by
  obtain ⟨F, hF, hf, q, hs, ho⟩ := finite_quotient_power_relator hw hn
  exact ⟨F, hF, hf, q, hs, ho, hereditarily_embeddable_power_kernel e h₁ h₂ hg q ho⟩

end B0192
