module

public import B0192.Criteria.Powers.Factors
public import B0192.Criteria.Powers.Derivative
public import B0192.Complex.Power.Theorems

public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B I J U V k : Type u} [Group A] [Group B] [Field k] [Finite J] [Finite V]

theorem isCoherent_power_product (p : FreeGroup I →* A) (q : FreeGroup U →* B)
    (w : J → FreeGroup I) (z : V → FreeGroup U) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (hw : p.ker = Subgroup.normalClosure (Set.range w))
    (hz : q.ker = Subgroup.normalClosure (Set.range z))
    (ha : IsHereditarilyHughesFreeEmbeddable A) (hb : IsHereditarilyHughesFreeEmbeddable B)
    (hA : HasTriangularDerivatives k p (MonoidHom.id A) w)
    (hB : HasTriangularDerivatives k q (MonoidHom.id B) z)
    (u : Monoid.Coprod A B) (hl : ∀ a : A, ¬ IsConj u (inl a))
    (hr : ∀ b : B, ¬ IsConj u (inr b))
    (hu : ∀ y : Monoid.Coprod A B, ∀ n : ℕ, 2 ≤ n → u ≠ y ^ n)
    (n : ℕ) (hn : 0 < n) {F : Type} [Group F] [Finite F]
    (f : (Monoid.Coprod A B ⧸ Subgroup.normalClosure {u ^ n}) →* F)
    (ho : orderOf (f (QuotientGroup.mk u)) = n) :
    IsCoherent (MonoidAlgebra k (Monoid.Coprod A B ⧸ Subgroup.normalClosure {u ^ n})) := by
  let R := Subgroup.normalClosure {u ^ n}
  let N := Subgroup.normalClosure {u}
  let g := QuotientGroup.mk' R
  let t := QuotientGroup.mk' N
  have hk : R ≤ t.ker := by
    rw [QuotientGroup.ker_mk']
    apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr (N.pow_mem
      (Subgroup.subset_normalClosure (Set.mem_singleton u)) n)
  let π := QuotientGroup.lift R t hk
  have ha' := (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (ha ⊤)).1
  have hb' := (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hb ⊤)).1
  obtain ⟨hl', hr', ht⟩ := oneRelatorProductIndicability A B u ha' hb' hl hr hu
  obtain ⟨a, e, hs, he⟩ := productBasis A B u ha' hb' hl hr hu
  have hf := hereditarily_embeddable_power_kernel e
    (fun i => isConj_iff.mpr ⟨a i, (he i).symm⟩) (conjugate_basis_orbit a e hs he)
    (oneRelatorProductHereditary A B u ha hb hl hr hu) f ho
  obtain ⟨L, hc, hlen, hx, _⟩ := isAmalgam_coprod.exists_cyclically_reduced hl hr
  have hc' : IsConj u (coprodWord L) := hc
  have hprefix := oneRelatorProductPrefixes A B _ t L QuotientGroup.mk_surjective ht
    ((QuotientGroup.ker_mk' N).trans (normalClosure_eq_of_isConj hc')) (by
      intro x hx'
      refine ⟨fun h => (hx x hx').1 (hl' ?_), fun h => (hx x hx').2 (hr' ?_)⟩
      · exact h.trans (map_one (t.comp inl)).symm
      exact h.trans (map_one (t.comp inr)).symm)
  obtain ⟨D, hD, hne, hi⟩ := exists_derivative_of_prefixes k g π L hlen hprefix
  obtain ⟨l, r, s, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    exists_free_product_presentation p q w z hp hq hw hz
  obtain ⟨v, hv⟩ := h₅ (coprodWord L)
  have hc'' : IsConj u (s v) := hv.symm ▸ hc'
  have hg : g.ker = Subgroup.normalClosure {s v ^ n} := by
    rw [QuotientGroup.ker_mk']
    exact normalClosure_eq_of_isConj (hc''.pow n)
  have hd := hA.sum hB l r h₁ h₂ (g.comp s) (g.comp inl) (g.comp inr)
    (fun a => congrArg g (h₃ a)) (fun b => congrArg g (h₄ b)) π hl' hr'
  have ho' : orderOf (f (g (s v))) = n := (orderOf_map_of_isConj (f.comp g) hc'').trans ho
  have H := isCoherent_of_power_relation h₅ h₆ g QuotientGroup.mk_surjective v n hn hg f ho'
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hf ⊤)) π ht hd D hD
    (by rw [hv]; exact hne) (by rw [hv]; exact hi) ⊤
  exact isCoherent_groupAlgebra_of_finiteIndex_subgroup _ H.1

end B0192
