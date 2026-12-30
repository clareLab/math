module

public import B0194.Groups.SemidirectExtension
public import B0194.Groups.Indicable
public import B0194.Groups.QuotientClass

@[expose] public noncomputable section

namespace B0194

open SemidirectProduct
open scoped Classical

variable {G : Type*} [Group G]

theorem exists_surjective_int_of_nontrivial [Group.FG G] (f : G →* Multiplicative ℤ)
    (h : ∃ t, f t ≠ 1) : ∃ g : G →* Multiplicative ℤ, Function.Surjective g := by
  obtain ⟨t, ht⟩ := h
  have : Group.FG f.range := Group.fg_of_surjective f.rangeRestrict_surjective
  have : Infinite f.range := by
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    have hp : (f.rangeRestrict t) ^ Nat.card f.range = 1 := pow_card_eq_one'
    have he : f t ^ Nat.card f.range = 1 := congrArg Subtype.val hp
    have hz : (Nat.card f.range : ℤ) * (f t).toAdd = 0 := by
      simpa using congrArg Multiplicative.toAdd he
    exact ht (Multiplicative.toAdd.injective
      ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Nat.card_pos.ne')))
  obtain ⟨g, hg⟩ := exists_surjective_int_of_infinite f.range
  exact ⟨g.comp f.rangeRestrict, hg.comp f.rangeRestrict_surjective⟩

namespace SemidirectExtension

theorem locallyIndicable (hl : LocallyIndicable G) : LocallyIndicable (Extension G) := by
  let p : Extension G →* G :=
    { toFun := SemidirectProduct.right
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  intro H hn hg
  by_cases h : H.map p = ⊥
  · have hr (t : H) : t.val.right = 1 := h.le (show p t ∈ H.map p from ⟨t, t.property, rfl⟩)
    have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hg
    have he : ∃ t : H, t.val.left ≠ 1 := by
      by_contra! h1
      exact hn (eq_bot_iff.mpr fun x hx =>
        SemidirectProduct.ext (h1 ⟨x, hx⟩) (hr ⟨x, hx⟩))
    obtain ⟨t, ht⟩ := he
    obtain ⟨k, hk⟩ := Function.ne_iff.mp ht
    let f : H →* Multiplicative ℤ :=
      { toFun := fun x => x.val.left k
        map_one' := rfl
        map_mul' := fun x y => by
          change x.val.left k * y.val.left (x.val.right⁻¹ * k) = _
          rw [hr x, inv_one, one_mul] }
    exact exists_surjective_int_of_nontrivial f ⟨t, hk⟩
  obtain ⟨f, hf⟩ := hl _ h (Subgroup.FG.map_hom hg p)
  exact ⟨f.comp (p.subgroupMap H), hf.comp (p.subgroupMap_surjective H)⟩

theorem exists_centralizer (H : Subgroup G) :
    ∃ c : Extension G, c.right = 1 ∧ ∀ t : G, Commute (inr t) c ↔ t ∈ H := by
  let b : G → Multiplicative ℤ := fun k => if k ∈ H then Multiplicative.ofAdd 1 else 1
  let c : Extension G := ⟨b, 1⟩
  refine ⟨c, rfl, fun t => ?_⟩
  constructor
  · intro h
    have he := congrArg (fun x : Extension G => x.left t) h.eq
    change 1 * b (t⁻¹ * t) = b t * 1 at he
    by_contra ht
    rw [one_mul, mul_one, inv_mul_cancel, show b 1 = _ from ite_eq_left H.one_mem,
      show b t = _ from ite_eq_right ht] at he
    exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Multiplicative.toAdd he)
  · intro ht
    change (inr t : Extension G) * c = c * inr t
    refine SemidirectProduct.ext (funext fun k => ?_) (by simp [c])
    change 1 * b (t⁻¹ * k) = b k * 1
    simp [b, H.mul_mem_cancel_left (H.inv_mem ht)]

end SemidirectExtension

end B0194
