module

public import B0192.LocallyIndicable.OrderedQuotient
public import B0192.GraphRing.FiniteFactors

public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B : Type u} [Group A] [Group B]

theorem hasFactorInjections_iff_mixed (w : Monoid.Coprod A B) :
    HasFactorInjections w ↔ ∀ x ∈ (relatorProjection w).ker, (¬ IsMixed x) → x = 1 := by
  let p := relatorProjection w
  constructor
  · intro h x hx hn
    by_contra he
    apply hn
    have hu {C : Type u} [Group C] (f : C →* Monoid.Coprod A B)
        (hi : Function.Injective (p.comp f)) (a : C) : ¬ IsConj x (f a) := by
      intro hc
      obtain ⟨g, hg⟩ := isConj_iff.mp hc
      have hh := congrArg p hg
      rw [map_mul, map_mul, show p x = 1 from hx, map_inv, mul_one, mul_inv_cancel] at hh
      have ha : a = 1 := hi (hh.symm.trans (map_one (p.comp f)).symm)
      rw [ha, map_one] at hg
      apply he
      have := congrArg (fun z => g⁻¹ * z * g) hg
      simpa [mul_assoc] using this
    exact ⟨hu inl h.1, hu inr h.2⟩
  intro h
  have hi {C : Type u} [Group C] (f : C →* Monoid.Coprod A B)
      (hf : Function.Injective f) (hn : ∀ a, ¬ IsMixed (f a)) :
      Function.Injective (p.comp f) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro a ha
    exact hf ((h (f a) ha (hn a)).trans (map_one f).symm)
  exact ⟨hi inl inl_injective (fun a ha => ha.1 a (IsConj.refl _)),
    hi inr inr_injective (fun b hb => hb.2 b (IsConj.refl _))⟩

theorem ordered_free_product_criterion (w : Monoid.Coprod A B)
    (S : Finset (Monoid.Coprod A B)) (hs : S.Nonempty) :
    (HasFactorInjections w ∧
      IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})) ↔
      ∀ (H : Subgroup (Monoid.Coprod A B)) (U : Finset (Monoid.Coprod A B))
        (d : Monoid.Coprod A B → ℕ), H.FG →
        (∀ a ∈ U, a * w * a⁻¹ ∈ H) → StrictlyOrderedTranslates H U S d →
        DetectsCharacters (conjugateRelators H w U) →
          H ≤ Subgroup.normalClosure {w} ∧ ∀ x ∈ H, (¬ IsMixed x) → x = 1 := by
  rw [hasFactorInjections_iff_mixed, and_comm]
  have hh := ordered_quotient_criterion (relatorProjection w) QuotientGroup.mk_surjective
    w (QuotientGroup.ker_mk' _) (fun x => ¬ IsMixed x) S hs
  rw [show (relatorProjection w).ker = _ from QuotientGroup.ker_mk' _] at hh ⊢
  exact hh


end B0192
