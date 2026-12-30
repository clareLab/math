module

public import B0192.GraphRing.FreeProduct
public import B0192.Tree.AlternatingWord

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B G : Type u} [Group A] [Group B] [Group G]

theorem nonpower_of_isConj {x y : G} (h : IsConj x y)
    (hx : ∀ (z : G) (n : ℕ), 2 ≤ n → x ≠ z ^ n) :
    ∀ (z : G) (n : ℕ), 2 ≤ n → y ≠ z ^ n := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h.symm
  rintro z n hn rfl
  exact hx (g * z * g⁻¹) n hn (by rw [conj_pow, hg])

def coprodWord (L : List (A × B)) : Monoid.Coprod A B :=
  alternatingProduct inl inr L

theorem alternatingProduct_mixed {P : Type u} [Group P] {l : A →* P} {r : B →* P}
    {L : List (A × B)} (hn : 2 ≤ L.length)
    (hm : ∀ M, IsConj (alternatingProduct l r L) (alternatingProduct l r M) →
      L.length ≤ M.length) :
    (∀ x, ¬ IsConj (alternatingProduct l r L) (l x)) ∧
      ∀ y, ¬ IsConj (alternatingProduct l r L) (r y) := by
  constructor
  · intro x hx
    have hh := hm [(x, 1)] (by simpa [alternatingProduct] using hx)
    exact (show ¬ 2 ≤ 1 by decide) (hn.trans hh)
  intro y hy
  have hh := hm [(1, y)] (by simpa [alternatingProduct] using hy)
  exact (show ¬ 2 ≤ 1 by decide) (hn.trans hh)

theorem oneRelatorProduct_iff_alternating (C : (G : Type u) → [Group G] → Prop)
    (heq : ∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → C G → C H)
    (h : ∀ (A B : Type u) [Group A] [Group B], C A → C B →
      ∀ (a : A) (b : B), a ≠ 1 → b ≠ 1 →
        C (Monoid.Coprod A B ⧸ Subgroup.normalClosure {inl a * inr b})) :
    (∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
      C A → C B → (∀ a : A, ¬ IsConj w (inl a)) → (∀ b : B, ¬ IsConj w (inr b)) →
      (∀ (y : Monoid.Coprod A B) (n : ℕ), 2 ≤ n → w ≠ y ^ n) →
        C (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})) ↔
    ∀ (A B : Type u) [Group A] [Group B] (L : List (A × B)), C A → C B →
      2 ≤ L.length → (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) →
      (∀ M, IsConj (coprodWord L) (coprodWord M) → L.length ≤ M.length) →
      (∀ (y : Monoid.Coprod A B) (n : ℕ), 2 ≤ n → coprodWord L ≠ y ^ n) →
        C (Monoid.Coprod A B ⧸ Subgroup.normalClosure {coprodWord L}) := by
  constructor
  · intro f A B _ _ L ha hb hn _ hm hp
    obtain ⟨hl, hr⟩ := alternatingProduct_mixed (P := Monoid.Coprod A B)
      (l := inl) (r := inr) hn hm
    exact f A B _ ha hb hl hr hp
  intro f A B _ _ w ha hb hl hr hp
  obtain ⟨L, hc, hn, he, hm⟩ := isAmalgam_coprod.exists_cyclically_reduced hl hr
  apply heq (QuotientGroup.quotientMulEquivOfEq (normalClosure_eq_of_isConj hc.symm))
  by_cases ht : 2 ≤ L.length
  · exact f A B L ha hb ht he (fun M hM => hm M (hc.trans hM)) (nonpower_of_isConj hc hp)
  obtain ⟨x, U, rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hn)
  have hu : U = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at ht; omega)
  subst U
  have hx := he x (by simp)
  rw [alternatingProduct_cons, alternatingProduct_nil, mul_one]
  exact h A B ha hb x.1 x.2 hx.1 hx.2

theorem oneRelatorProductEmbedding_iff_alternating :
    OneRelatorProductEmbedding.{u} ↔
    ∀ (A B : Type u) [Group A] [Group B] (L : List (A × B)),
      IsHughesFreeEmbeddable A → IsHughesFreeEmbeddable B →
      2 ≤ L.length → (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) →
      (∀ M, IsConj (coprodWord L) (coprodWord M) → L.length ≤ M.length) →
      (∀ (y : Monoid.Coprod A B) (n : ℕ), 2 ≤ n → coprodWord L ≠ y ^ n) →
        IsHughesFreeEmbeddable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {coprodWord L}) :=
  oneRelatorProduct_iff_alternating IsHughesFreeEmbeddable
    isHughesFreeEmbeddable_of_mulEquiv
    fun _ _ _ _ ha hb _ _ hx hy =>
      isHughesFreeEmbeddable_of_two_syllables ha hb hx hy (.refl _)

theorem oneRelatorProductHereditary_iff_alternating :
    OneRelatorProductHereditary.{u} ↔
    ∀ (A B : Type u) [Group A] [Group B] (L : List (A × B)),
      IsHereditarilyHughesFreeEmbeddable A → IsHereditarilyHughesFreeEmbeddable B →
      2 ≤ L.length → (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) →
      (∀ M, IsConj (coprodWord L) (coprodWord M) → L.length ≤ M.length) →
      (∀ (y : Monoid.Coprod A B) (n : ℕ), 2 ≤ n → coprodWord L ≠ y ^ n) →
        IsHereditarilyHughesFreeEmbeddable
          (Monoid.Coprod A B ⧸ Subgroup.normalClosure {coprodWord L}) :=
  oneRelatorProduct_iff_alternating IsHereditarilyHughesFreeEmbeddable
    isHereditarilyHughesFreeEmbeddable_of_mulEquiv
    fun _ _ _ _ ha hb _ _ hx hy =>
      isHereditarilyHughesFreeEmbeddable_of_two_syllables ha hb hx hy (.refl _)

end B0192
