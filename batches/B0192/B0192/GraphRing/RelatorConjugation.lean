module

public import B0192.GraphRing.RelatorBasis

@[expose] public section

namespace B0192

universe u

open Monoid.Coprod

variable {A B C D : Type u} [Group A] [Group B] [Group C] [Group D]

def HasRelativeEmbedding (w : Monoid.Coprod A B) : Prop :=
  HasFactorInjections w ∧ HasRelativeCombination w ∧ HasCohenLyndonBasis w

theorem HasRelativeEmbedding.map {w : Monoid.Coprod A B}
    (h : HasRelativeEmbedding w) (i : A →* C) (j : B →* D)
    (hi : Function.Injective i) (hj : Function.Injective j) :
    HasRelativeEmbedding (coprodMap i j w) := by
  obtain ⟨hl, _, hc⟩ := h.1.map i j hi hj
  exact ⟨hl, hc h.2.1, h.2.2.coprodMap h.1 i j hi hj⟩

theorem HasRelativeEmbedding.of_isConj {w v : Monoid.Coprod A B}
    (h : HasRelativeEmbedding w) (hc : IsConj w v) : HasRelativeEmbedding v := by
  let P (N : Subgroup (Monoid.Coprod A B)) [N.Normal] :=
    let l := (QuotientGroup.mk' N).comp (inl : A →* Monoid.Coprod A B)
    let r := (QuotientGroup.mk' N).comp (inr : B →* Monoid.Coprod A B)
    Function.Injective l ∧ Function.Injective r ∧ RelativeCombination l r
  have he (N : Subgroup (Monoid.Coprod A B)) [N.Normal] (hn : Subgroup.normalClosure {w} = N) :
      P N := by
    subst N
    exact ⟨h.1.1, h.1.2, h.2.1⟩
  have hh := he _ (normalClosure_eq_of_isConj hc)
  exact ⟨⟨hh.1, hh.2.1⟩, hh.2.2, hasCohenLyndonBasis_of_isConj hc h.2.2⟩

theorem hasRelativeEmbedding_of_two_syllables (ha : IsLocallyIndicable A)
    (hb : IsLocallyIndicable B) {a : A} {b : B} (hx : a ≠ 1) (hy : b ≠ 1) :
    HasRelativeEmbedding ((inl a : Monoid.Coprod A B) * inr b) := by
  have hh := isAmalgam_quotient a b⁻¹
  have hi := injective_amalgamMap ha hb hx (inv_ne_one.mpr hy)
  have he : HasFactorInjections ((inl a : Monoid.Coprod A B) * (inr b⁻¹)⁻¹) ∧
      HasRelativeCombination ((inl a : Monoid.Coprod A B) * (inr b⁻¹)⁻¹) :=
    ⟨hi, relativeCombination_of_cosetTree hh.isTree⟩
  rw [map_inv, inv_inv] at he
  exact ⟨he.1, he.2, hasCohenLyndonBasis_of_two_syllables ha hb hx hy⟩

theorem hasRelativeEmbedding_of_alternating
    (ha : IsLocallyIndicable A) (hb : IsLocallyIndicable B)
    {w : Monoid.Coprod A B} (hm : IsMixed w) (hp : ¬ IsProperPower w)
    (h : ∀ L : List (A × B), IsConj w (coprodWord L) → 2 ≤ L.length →
      (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) →
      (∀ M, IsConj (coprodWord L) (coprodWord M) → L.length ≤ M.length) →
      ¬ IsProperPower (coprodWord L) → HasRelativeEmbedding (coprodWord L)) :
    HasRelativeEmbedding w := by
  obtain ⟨L, hc, hn, he, hl⟩ := isAmalgam_coprod.exists_cyclically_reduced hm.1 hm.2
  apply HasRelativeEmbedding.of_isConj _ hc.symm
  by_cases ht : 2 ≤ L.length
  · apply h L hc ht he (fun M hM => hl M (hc.trans hM))
    rintro ⟨y, n, hy, hq⟩
    exact nonpower_of_isConj hc
      (fun z k hk hz => hp ⟨z, k, hk, hz⟩) y n hy hq
  obtain ⟨x, U, rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hn)
  have hu : U = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at ht; omega)
  subst U
  have hx := he x (by simp)
  rw [alternatingProduct_cons, alternatingProduct_nil, mul_one]
  exact hasRelativeEmbedding_of_two_syllables ha hb hx.1 hx.2

end B0192
