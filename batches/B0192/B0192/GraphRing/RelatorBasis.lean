module

public import B0192.GraphRing.OneRelatorProduct
public import B0192.Tree.PushoutBasis
public import B0192.CrossedProduct.AmalgamPresentation

@[expose] public section

namespace B0192

universe u

open Monoid.Coprod

variable {A B C D G : Type u} [Group A] [Group B] [Group C] [Group D] [Group G]

def HasCohenLyndonBasis (w : G) : Prop :=
  let N := Subgroup.normalClosure {w}
  ∃ (s : (G ⧸ N) → G) (e : FreeGroup (G ⧸ N) ≃* N),
    (∀ g, QuotientGroup.mk' N (s g) = g) ∧
    ∀ g, (e (FreeGroup.of g)).val = s g * w * (s g)⁻¹

theorem hasCohenLyndonBasis_iff (w : G) :
    HasCohenLyndonBasis w ↔
      HasConjugateBasis (QuotientGroup.mk' (Subgroup.normalClosure {w})) w := by
  have he {E : Type u} [Group E] (p : G →* E) (N : Subgroup G) (h : p.ker = N) :
      (∃ (s : E → G) (e : FreeGroup E ≃* N), (∀ g, p (s g) = g) ∧
        ∀ g, (e (FreeGroup.of g)).val = s g * w * (s g)⁻¹) ↔ HasConjugateBasis p w := by
    subst N
    rfl
  exact he _ _ (QuotientGroup.ker_mk' _)

theorem IsGroupPushout.hasCohenLyndonBasis {i : C →* A} {j : C →* B}
    {l : A →* G} {r : B →* G} (h : IsGroupPushout i j l r)
    {w : A} (hi : Function.Injective ((QuotientGroup.mk' (Subgroup.normalClosure {w})).comp i))
    (hj : Function.Injective j) (hw : HasCohenLyndonBasis w) : HasCohenLyndonBasis (l w) := by
  obtain ⟨t, ht, he⟩ := h.quotient w
  rw [hasCohenLyndonBasis_iff] at hw ⊢
  exact he.hasConjugateBasis h _ (fun x => (ht x).symm) (fun _ => rfl)
    hi (he.injective hi hj).1 hw

theorem HasCohenLyndonBasis.coprodMap {w : Monoid.Coprod A B}
    (hw : HasCohenLyndonBasis w) (hf : HasFactorInjections w)
    (i : A →* C) (j : B →* D) (hi : Function.Injective i) (hj : Function.Injective j) :
    HasCohenLyndonBasis (coprodMap i j w) := by
  have hh := (isGroupPushout_inl (B := B) i).hasCohenLyndonBasis hf.1 hi hw
  have hk := (hf.map_left i hi).1
  rw [← coprodMap_eq i j w]
  exact (isGroupPushout_inr (A := C) j).hasCohenLyndonBasis hk.2 hj hh

theorem hasCohenLyndonBasis_of_isConj {w v : G} (h : IsConj w v)
    (hw : HasCohenLyndonBasis w) : HasCohenLyndonBasis v := by
  have hn := normalClosure_eq_of_isConj h
  suffices ∀ (N : Subgroup G) [N.Normal], Subgroup.normalClosure {w} = N →
      ∃ (s : (G ⧸ N) → G) (e : FreeGroup (G ⧸ N) ≃* N),
        (∀ g, QuotientGroup.mk' N (s g) = g) ∧
        ∀ g, (e (FreeGroup.of g)).val = s g * v * (s g)⁻¹ from this _ hn
  intro N _ hN
  subst N
  obtain ⟨a, ha⟩ := isConj_iff.mp h
  obtain ⟨s, e, hs, he⟩ := hw
  let q := QuotientGroup.mk' (Subgroup.normalClosure {w})
  let d := Equiv.mulRight (q a)
  refine ⟨fun g => s (d g) * a⁻¹, (FreeGroup.freeGroupCongr d).trans e, ?_, ?_⟩
  · intro g
    rw [map_mul, map_inv, hs]
    exact mul_inv_cancel_right _ _
  intro g
  change (e (FreeGroup.map d (FreeGroup.of g))).val = _
  rw [FreeGroup.map.of, he, ← ha]
  simp [mul_assoc]

theorem hasCohenLyndonBasis_of_two_syllables (ha : IsLocallyIndicable A)
    (hb : IsLocallyIndicable B) {a : A} {b : B} (hx : a ≠ 1) (hy : b ≠ 1) :
    HasCohenLyndonBasis ((inl a : Monoid.Coprod A B) * inr b) := by
  have hh := isAmalgam_coprod.exists_basis_of_locallyIndicable ha hb hx (inv_ne_one.mpr hy)
  have he : HasCohenLyndonBasis ((inl a : Monoid.Coprod A B) * (inr b⁻¹)⁻¹) := hh
  rwa [map_inv, inv_inv] at he

end B0192
