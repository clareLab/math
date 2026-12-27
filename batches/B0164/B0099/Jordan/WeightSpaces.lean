module

public import B0099.Jordan.Centralizer
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

namespace B0099

theorem sum_range_sub_div_two (n : ℕ) : ∑ a ∈ Finset.range n, (n - a) / 2 = n ^ 2 / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [ih]
    rcases Nat.even_or_odd' n with ⟨h, rfl | rfl⟩
    · rw [show (2 * h) ^ 2 = 4 * (h * h) by ring,
        show (2 * h + 1) ^ 2 = 4 * (h * h + h) + 1 by ring]
      omega
    · rw [show (2 * h + 1) ^ 2 = 4 * (h * h + h) + 1 by ring,
        show (2 * h + 1 + 1) ^ 2 = 4 * (h * h + 2 * h + 1) by ring]
      omega

theorem card_pairs (q : ℕ) :
    Fintype.card {x : Fin q × Fin q // 2 * x.2.val + x.1.val + 2 ≤ q} = q ^ 2 / 4 := by
  rw [Fintype.card_congr (β := Σ a : Fin q, Fin ((q - a.val) / 2))
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2.val, by have := x.2; omega⟩⟩
      invFun := fun y => ⟨(y.1, ⟨y.2.val, by have := y.2.isLt; have := y.1.isLt; omega⟩), by
        have := y.2.isLt
        show 2 * y.2.val + y.1.val + 2 ≤ q
        omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun a => (q - a) / 2) q).trans (sum_range_sub_div_two q)

variable {r q : ℕ} {F : Type*} [Field F]

theorem weightPreservingMatrix_sub_ne_zero {C : Matrix (JordanBasis r q) (JordanBasis r q) F}
    (hC : jordanMatrix r q F * C = C * jordanMatrix r q F) {x y : JordanBasis r q}
    (h : (weightPreservingMatrix r q F - C) x y ≠ 0) :
    weight y < weight x ∨ (x.1.1 = y.1.1 ∧ weight x = weight y ∧
      (weight x < 0 ∧ y.1.2.1.val < x.1.2.1.val ∨ 0 ≤ weight x ∧ x.1.2.1.val ≤ y.1.2.1.val)) ∨
      (weight x = weight y ∧ x.1.2.1.val = y.1.2.1.val ∧ x.1.2.2.val = y.1.2.2.val) := by
  rw [Matrix.sub_apply] at h
  by_cases hB : weightPreservingMatrix r q F x y = 0
  · rw [hB, zero_sub, neg_ne_zero] at h
    obtain ⟨h1, h2⟩ := weight_le_of_commute hC h
    rcases lt_or_eq_of_le h1 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inr ⟨h3.symm, h2 h3.symm⟩)
  · exact Or.inr (Or.inl (weightPreservingMatrix_ne_zero hB))

theorem rank_weightPreservingMatrix_sub_ge {C : Matrix (JordanBasis r q) (JordanBasis r q) F}
    (hC : jordanMatrix r q F * C = C * jordanMatrix r q F) :
    2 * r * (q ^ 2 / 4) ≤ (weightPreservingMatrix r q F - C).rank := by
  obtain ⟨s, hs⟩ : ∃ s : (Fin r × {x : Fin q × Fin q // 2 * x.2.val + x.1.val + 2 ≤ q}) ⊕
      (Fin r × {x : Fin q × Fin q // 2 * x.2.val + x.1.val + 2 ≤ q}) → JordanBasis r q,
      ∀ t, ((s (Sum.inl t)).1.1 = t.1 ∧
          (s (Sum.inl t)).1.2.1.val = t.2.1.1.val + 2 * t.2.1.2.val + 1 ∧
          (s (Sum.inl t)).1.2.2.val = 2 * t.2.1.2.val + 1) ∧
        ((s (Sum.inr t)).1.1 = t.1 ∧
          (s (Sum.inr t)).1.2.1.val = t.2.1.1.val + 2 * t.2.1.2.val ∧
          (s (Sum.inr t)).1.2.2.val = 2 * t.2.1.1.val + 2 * t.2.1.2.val + 1) :=
    ⟨Sum.elim
      (fun t => basisIndex t.1 (t.2.1.1.val + 2 * t.2.1.2.val + 1) (2 * t.2.1.2.val + 1)
        (by have := t.2.2; omega) (by omega))
      (fun t => basisIndex t.1 (t.2.1.1.val + 2 * t.2.1.2.val)
        (2 * t.2.1.1.val + 2 * t.2.1.2.val + 1) (by have := t.2.2; omega) (by omega)),
      fun _ => ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
  obtain ⟨u, hu⟩ : ∃ u : (Fin r × {x : Fin q × Fin q // 2 * x.2.val + x.1.val + 2 ≤ q}) ⊕
      (Fin r × {x : Fin q × Fin q // 2 * x.2.val + x.1.val + 2 ≤ q}) → JordanBasis r q,
      ∀ t, ((u (Sum.inl t)).1.1 = t.1 ∧
          (u (Sum.inl t)).1.2.1.val = t.2.1.1.val + 2 * t.2.1.2.val ∧
          (u (Sum.inl t)).1.2.2.val = 2 * t.2.1.2.val) ∧
        ((u (Sum.inr t)).1.1 = t.1 ∧
          (u (Sum.inr t)).1.2.1.val = t.2.1.1.val + 2 * t.2.1.2.val + 1 ∧
          (u (Sum.inr t)).1.2.2.val = 2 * t.2.1.1.val + 2 * t.2.1.2.val + 2) :=
    ⟨Sum.elim
      (fun t => basisIndex t.1 (t.2.1.1.val + 2 * t.2.1.2.val) (2 * t.2.1.2.val)
        (by have := t.2.2; omega) (by omega))
      (fun t => basisIndex t.1 (t.2.1.1.val + 2 * t.2.1.2.val + 1)
        (2 * t.2.1.1.val + 2 * t.2.1.2.val + 2) (by have := t.2.2; omega) (by omega)),
      fun _ => ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : (Fin r × {x : Fin q × Fin q // 2 * x.2.val + x.1.val + 2 ≤ q}) ⊕
      (Fin r × {x : Fin q × Fin q // 2 * x.2.val + x.1.val + 2 ≤ q}) → ℤ ×ₗ (ℤ ×ₗ ℕ),
      ∀ t, β (Sum.inl t) = toLex (-((t.2.1.1.val : ℤ) + 1), toLex ((t.2.1.2.val : ℤ), t.1.val)) ∧
        β (Sum.inr t) = toLex ((t.2.1.1.val : ℤ), toLex (-(t.2.1.2.val : ℤ), t.1.val)) :=
    ⟨Sum.elim (fun t => toLex (-((t.2.1.1.val : ℤ) + 1), toLex ((t.2.1.2.val : ℤ), t.1.val)))
      (fun t => toLex ((t.2.1.1.val : ℤ), toLex (-(t.2.1.2.val : ℤ), t.1.val))),
      fun _ => ⟨rfl, rfl⟩⟩
  have hinj : Function.Injective β := by
    intro t t' h
    rcases t with t | t <;> rcases t' with t' | t'
    · rw [(hβ t).1, (hβ t').1] at h
      simp only [toLex_inj, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      exact congrArg Sum.inl (Prod.ext (Fin.ext h3)
        (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))))
    · rw [(hβ t).1, (hβ t').2] at h
      simp only [toLex_inj, Prod.mk.injEq] at h
      omega
    · rw [(hβ t).2, (hβ t').1] at h
      simp only [toLex_inj, Prod.mk.injEq] at h
      omega
    · rw [(hβ t).2, (hβ t').2] at h
      simp only [toLex_inj, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      exact congrArg Sum.inr (Prod.ext (Fin.ext h3)
        (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))))
  have hd : ∀ t, (weightPreservingMatrix r q F - C) (s t) (u t) ≠ 0 := by
    intro t
    have e1 := weight_eq (s t)
    have e2 := weight_eq (u t)
    have hC0 : C (s t) (u t) = 0 := by
      by_contra h0
      have h1 := (weight_le_of_commute hC h0).2
      rcases t with t | t
      · obtain ⟨⟨a1, a2, a3⟩, -⟩ := hs t
        obtain ⟨⟨b1, b2, b3⟩, -⟩ := hu t
        have := h1 (by omega)
        omega
      · obtain ⟨-, ⟨a1, a2, a3⟩⟩ := hs t
        obtain ⟨-, ⟨b1, b2, b3⟩⟩ := hu t
        have := h1 (by omega)
        omega
    rw [Matrix.sub_apply, hC0, sub_zero, weightPreservingMatrix_apply]
    rcases t with t | t
    · obtain ⟨⟨a1, a2, a3⟩, -⟩ := hs t
      obtain ⟨⟨b1, b2, b3⟩, -⟩ := hu t
      rw [a1, b1]
      simp only [true_and]
      split_ifs <;> first | exact one_ne_zero | exact neg_ne_zero.mpr one_ne_zero | omega
    · obtain ⟨-, ⟨a1, a2, a3⟩⟩ := hs t
      obtain ⟨-, ⟨b1, b2, b3⟩⟩ := hu t
      rw [a1, b1]
      simp only [true_and]
      split_ifs <;> first | exact one_ne_zero | exact neg_ne_zero.mpr one_ne_zero | omega
  have hl : ∀ t t', (weightPreservingMatrix r q F - C) (s t) (u t') ≠ 0 → β t' ≤ β t := by
    intro t t' h
    have e1 := weight_eq (s t)
    have e2 := weight_eq (u t')
    have hcases := weightPreservingMatrix_sub_ne_zero hC h
    rcases t with t | t <;> rcases t' with t' | t'
    · obtain ⟨⟨a1, a2, a3⟩, -⟩ := hs t
      obtain ⟨⟨b1, b2, b3⟩, -⟩ := hu t'
      rw [(hβ t).1, (hβ t').1]
      simp only [Prod.Lex.toLex_le_toLex]
      rcases hcases with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · omega
      · have := congrArg Fin.val (a1.symm.trans (h1.trans b1))
        omega
      · omega
    · obtain ⟨⟨a1, a2, a3⟩, -⟩ := hs t
      obtain ⟨-, ⟨b1, b2, b3⟩⟩ := hu t'
      rw [(hβ t).1, (hβ t').2]
      simp only [Prod.Lex.toLex_le_toLex]
      rcases hcases with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
    · obtain ⟨-, ⟨a1, a2, a3⟩⟩ := hs t
      obtain ⟨⟨b1, b2, b3⟩, -⟩ := hu t'
      rw [(hβ t).2, (hβ t').1]
      simp only [Prod.Lex.toLex_le_toLex]
      omega
    · obtain ⟨-, ⟨a1, a2, a3⟩⟩ := hs t
      obtain ⟨-, ⟨b1, b2, b3⟩⟩ := hu t'
      rw [(hβ t).2, (hβ t').2]
      simp only [Prod.Lex.toLex_le_toLex]
      rcases hcases with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · omega
      · have := congrArg Fin.val (a1.symm.trans (h1.trans b1))
        omega
      · omega
  have key := card_le_rank_of_lowerTriangular (weightPreservingMatrix r q F - C) s u β hinj hd hl
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_pairs] at key
  rw [show 2 * r * (q ^ 2 / 4) = r * (q ^ 2 / 4) + r * (q ^ 2 / 4) by ring]
  exact key

theorem card_negativeWeight_le_rank (D : Matrix (JordanBasis 1 q) (JordanBasis 1 q) F)
    (hF : ∀ x y, D x y ≠ 0 → weight y ≤ weight x ∧ (weight y = weight x →
      (weight x < 0 → y.1.2.1.val ≤ x.1.2.1.val) ∧ (0 ≤ weight x → x.1.2.1.val ≤ y.1.2.1.val)))
    (hdiag : ∀ x, weight x < 0 → D x x - D (reflection x) (reflection x) = 1) :
    Fintype.card {x : JordanBasis 1 q // weight x < 0} ≤ D.rank := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (JordanBasis 1 q) (JordanBasis 1 q) F,
      N = coordinateProjection F (fun x : JordanBasis 1 q => decide (weight x < 0)) * D *
        coordinateProjection F (fun x : JordanBasis 1 q => decide (weight x < 0)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (JordanBasis 1 q) (JordanBasis 1 q) F,
      P = coordinateProjection F (fun x : JordanBasis 1 q => !decide (weight x < 0)) * D *
        coordinateProjection F (fun x : JordanBasis 1 q => !decide (weight x < 0)) := ⟨_, rfl⟩
  have hsplit : N.rank + P.rank ≤ D.rank := by
    rw [hN, hP]
    refine rank_projection_add_rank_projection_le _ _ D fun x y hx hy => ?_
    simp only [decide_eq_true_eq] at hx
    simp only [decide_eq_false_iff_not] at hy
    by_contra h
    have := (hF x y h).1
    omega
  have hadd : (N + -(P.submatrix reflectionEquiv reflectionEquiv).transpose).rank ≤
      N.rank + P.rank := by
    have h := B0044.rank_add_le N (-(P.submatrix reflectionEquiv reflectionEquiv).transpose)
    rwa [rank_neg, Matrix.rank_transpose, Matrix.rank_submatrix] at h
  have hentry : ∀ x y : JordanBasis 1 q, weight x < 0 → weight y < 0 →
      (N + -(P.submatrix reflectionEquiv reflectionEquiv).transpose) x y =
        D x y - D (reflection y) (reflection x) := by
    intro x y hx hy
    have hrx : ¬weight (reflection x) < 0 := by rw [weight_reflection]; omega
    have hry : ¬weight (reflection y) < 0 := by rw [weight_reflection]; omega
    have hNxy : N x y = D x y := by
      rw [hN, coordinateProjection_mul_mul_apply, ite_eq_left]
      exact ⟨by simpa using hx, by simpa using hy⟩
    have hPyx : P (reflection y) (reflection x) = D (reflection y) (reflection x) := by
      rw [hP, coordinateProjection_mul_mul_apply, ite_eq_left]
      exact ⟨by simpa using hry, by simpa using hrx⟩
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      reflectionEquiv_apply, reflectionEquiv_apply, ← sub_eq_add_neg, hNxy, hPyx]
  have hinj : Function.Injective
      fun t : {x : JordanBasis 1 q // weight x < 0} => toLex (weight t.1, t.1.1.2.1.val) := by
    intro t t' h
    simp only [toLex_inj, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 := weight_eq t.1
    have e2 := weight_eq t'.1
    exact Subtype.ext (jordanBasis_ext_iff.mpr ⟨Subsingleton.elim _ _, h2, by omega⟩)
  have key := card_le_rank_of_lowerTriangular
    (N + -(P.submatrix reflectionEquiv reflectionEquiv).transpose)
    (fun t : {x : JordanBasis 1 q // weight x < 0} => t.1) (fun t => t.1)
    (fun t => toLex (weight t.1, t.1.1.2.1.val)) hinj
    (fun t => by
      rw [hentry _ _ t.2 t.2, hdiag _ t.2]
      exact one_ne_zero)
    (fun t t' h => by
      rw [hentry _ _ t.2 t'.2] at h
      have ht := t.2
      have ht' := t'.2
      obtain ⟨-, c2, -⟩ := reflection_coord t.1
      obtain ⟨-, c2', -⟩ := reflection_coord t'.1
      have w1 := weight_reflection t.1
      have w2 := weight_reflection t'.1
      simp only [Prod.Lex.toLex_le_toLex]
      by_cases h1 : D t.1 t'.1 = 0
      · rw [h1, zero_sub, neg_ne_zero] at h
        obtain ⟨g1, g2⟩ := hF _ _ h
        rcases lt_or_eq_of_le g1 with g3 | g3
        · left
          omega
        · have := (g2 g3).2 (by omega)
          right
          exact ⟨by omega, by omega⟩
      · obtain ⟨g1, g2⟩ := hF _ _ h1
        rcases lt_or_eq_of_le g1 with g3 | g3
        · exact Or.inl g3
        · exact Or.inr ⟨g3, (g2 g3).1 ht⟩)
  omega

theorem rank_weightPreservingMatrix_sub_ge_of_one {C : Matrix (JordanBasis 1 q) (JordanBasis 1 q) F}
    (hC : jordanMatrix 1 q F * C = C * jordanMatrix 1 q F) :
    Fintype.card {x : JordanBasis 1 q // weight x < 0} ≤
      (weightPreservingMatrix 1 q F - C).rank := by
  refine card_negativeWeight_le_rank _ (fun x y h => ?_) fun x hx => ?_
  · rcases weightPreservingMatrix_sub_ne_zero hC h with h1 | ⟨-, h1, h2⟩ | ⟨h1, h2, -⟩
    · exact ⟨by omega, fun h => absurd h (by omega)⟩
    · exact ⟨by omega, fun _ => ⟨fun _ => by omega, fun _ => by omega⟩⟩
    · exact ⟨by omega, fun _ => ⟨fun _ => by omega, fun _ => by omega⟩⟩
  · have hx2 := x.2
    obtain ⟨x₀, a1, a2, a3⟩ : ∃ x₀ : JordanBasis 1 q, x₀.1.1 = x.1.1 ∧
        x₀.1.2.1.val = x.1.2.1.val ∧ x₀.1.2.2.val = 0 :=
      ⟨basisIndex x.1.1 x.1.2.1.val 0 x.1.2.1.isLt (by omega), rfl, rfl, rfl⟩
    obtain ⟨c1, c2, c3⟩ := reflection_coord x
    have h1 : C x x = C x₀ x₀ :=
      eq_of_commute_of_position hC _ x x x₀ x₀ rfl rfl rfl a1 a2 a3 a1 a2 a3
    have h2 : C (reflection x) (reflection x) = C x₀ x₀ :=
      eq_of_commute_of_position hC _ _ _ x₀ x₀ rfl rfl rfl (a1.trans c1.symm)
        (by omega) a3 (a1.trans c1.symm) (by omega) a3
    have hr : ¬weight (reflection x) < 0 := by rw [weight_reflection]; omega
    have e1 : weightPreservingMatrix 1 q F x x = 0 := by
      rw [weightPreservingMatrix_apply]
      simp [hx]
    have e2 : weightPreservingMatrix 1 q F (reflection x) (reflection x) = -1 := by
      rw [weightPreservingMatrix_apply]
      simp [hr]
    rw [Matrix.sub_apply, Matrix.sub_apply, e1, e2, h1, h2]
    ring

theorem weightPreservingMatrix_sub_negOddBlockProjection_apply (x y : JordanBasis r q) :
    (weightPreservingMatrix r q F - negOddBlockProjection r q F) x y =
      if x.1.1.val = y.1.1.val ∧ weight x = weight y ∧ weight y < 0 ∧
          (y.1.2.1.val < x.1.2.1.val ∨ x.1.2.1.val = y.1.2.1.val ∧ y.1.2.1.val % 2 = 1) then 1
      else if x.1.1.val = y.1.1.val ∧ weight x = weight y ∧ 0 ≤ weight y ∧
          x.1.2.1.val ≤ y.1.2.1.val ∧ ¬(x.1.2.1.val = y.1.2.1.val ∧ y.1.2.1.val % 2 = 1) then -1
      else 0 := by
  have ex := weight_eq x
  have ey := weight_eq y
  rw [Matrix.sub_apply, weightPreservingMatrix_apply, negOddBlockProjection_apply]
  by_cases hc : x.1.1 = y.1.1
  · simp only [hc, true_and]
    split_ifs <;> first | omega | norm_num
  · have hv : ¬x.1.1.val = y.1.1.val := fun h => hc (Fin.ext h)
    simp [hc, hv]

theorem rank_weightPreservingMatrix_sub_negOddBlockProjection_le :
    (weightPreservingMatrix r q F - negOddBlockProjection r q F).rank ≤
      Fintype.card {x : JordanBasis r q // weight x < 0} := by
  obtain ⟨π, hπ1, hπ2⟩ : ∃ π : JordanBasis r q → JordanBasis r q,
      (∀ x, x.1.2.1.val % 2 = 1 → π x = x) ∧ (∀ x, ¬x.1.2.1.val % 2 = 1 → π x = reflection x) :=
    ⟨fun x => if x.1.2.1.val % 2 = 1 then x else reflection x, fun _ h => ite_eq_left h,
      fun _ h => ite_eq_right h⟩
  refine rank_le_card_of_cols _ (fun t : {x : JordanBasis r q // weight x < 0} => π t.1)
    fun y => ?_
  have hy := y.2
  have hyi := y.1.2.1.isLt
  have ey := weight_eq y
  by_cases hw : weight y < 0
  · by_cases hodd : y.1.2.1.val % 2 = 1
    · exact Or.inl ⟨⟨y, hw⟩, fun x => by rw [hπ1 y hodd]⟩
    · by_cases hlast : y.1.2.1.val + 1 < q
      · obtain ⟨z, z1, z2, z3⟩ : ∃ z : JordanBasis r q, z.1.1 = y.1.1 ∧
            z.1.2.1.val = y.1.2.1.val + 1 ∧ z.1.2.2.val = y.1.2.2.val + 1 :=
          ⟨basisIndex y.1.1 (y.1.2.1.val + 1) (y.1.2.2.val + 1) hlast (by omega), rfl, rfl,
            rfl⟩
        have ez := weight_eq z
        have hz := congrArg Fin.val z1
        refine Or.inl ⟨⟨z, by omega⟩, fun x => ?_⟩
        have ex := weight_eq x
        rw [hπ1 z (by omega), weightPreservingMatrix_sub_negOddBlockProjection_apply,
          weightPreservingMatrix_sub_negOddBlockProjection_apply]
        exact if_congr (by omega) rfl (if_congr (by omega) rfl rfl)
      · refine Or.inr fun x => ?_
        have hxi := x.1.2.1.isLt
        rw [weightPreservingMatrix_sub_negOddBlockProjection_apply]
        split_ifs <;> first | rfl | omega
  · by_cases hodd : y.1.2.1.val % 2 = 1
    · by_cases hj : weight y < y.1.2.1.val
      · obtain ⟨z, z1, z2, z3⟩ : ∃ z : JordanBasis r q, z.1.1 = y.1.1 ∧
            z.1.2.1.val = y.1.2.1.val - 1 ∧ z.1.2.2.val = y.1.2.2.val - 1 :=
          ⟨basisIndex y.1.1 (y.1.2.1.val - 1) (y.1.2.2.val - 1) (by omega) (by omega), rfl,
            rfl, rfl⟩
        have ez := weight_eq z
        have hz := congrArg Fin.val z1
        obtain ⟨-, c2, -⟩ := reflection_coord z
        have wz := weight_reflection z
        refine Or.inl ⟨⟨reflection z, by omega⟩, fun x => ?_⟩
        have ex := weight_eq x
        rw [hπ2 (reflection z) (by omega), reflection_reflection,
          weightPreservingMatrix_sub_negOddBlockProjection_apply,
          weightPreservingMatrix_sub_negOddBlockProjection_apply]
        exact if_congr (by omega) rfl (if_congr (by omega) rfl rfl)
      · refine Or.inr fun x => ?_
        have hx := x.2
        have ex := weight_eq x
        rw [weightPreservingMatrix_sub_negOddBlockProjection_apply]
        split_ifs <;> first | rfl | omega
    · obtain ⟨-, c2, -⟩ := reflection_coord y
      have wy := weight_reflection y
      refine Or.inl ⟨⟨reflection y, by omega⟩, fun x => ?_⟩
      rw [hπ2 (reflection y) (by omega), reflection_reflection]

theorem card_negativeWeight_le_rank_weightPreservingMatrix_sub_negOddBlockProjection :
    Fintype.card {x : JordanBasis r q // weight x < 0} ≤
      (weightPreservingMatrix r q F - negOddBlockProjection r q F).rank := by
  obtain ⟨π, hπ1, hπ2⟩ : ∃ π : JordanBasis r q → JordanBasis r q,
      (∀ x, x.1.2.1.val % 2 = 1 → π x = x) ∧ (∀ x, ¬x.1.2.1.val % 2 = 1 → π x = reflection x) :=
    ⟨fun x => if x.1.2.1.val % 2 = 1 then x else reflection x, fun _ h => ite_eq_left h,
      fun _ h => ite_eq_right h⟩
  obtain ⟨β, hβ⟩ : ∃ β : {x : JordanBasis r q // weight x < 0} → ℤ ×ₗ (ℕ ×ₗ ℤ), ∀ t,
      β t = toLex (weight t.1, toLex (t.1.1.1.val, if t.1.1.2.1.val % 2 = 1 then
        (t.1.1.2.1.val : ℤ) else -(t.1.1.2.1.val : ℤ))) :=
    ⟨fun t => toLex (weight t.1, toLex (t.1.1.1.val, if t.1.1.2.1.val % 2 = 1 then
      (t.1.1.2.1.val : ℤ) else -(t.1.1.2.1.val : ℤ))), fun _ => rfl⟩
  have hinj : Function.Injective β := by
    intro t t' h
    rw [hβ, hβ] at h
    simp only [toLex_inj, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 := weight_eq t.1
    have e2 := weight_eq t'.1
    have hi : t.1.1.2.1.val = t'.1.1.2.1.val := by
      by_cases p1 : t.1.1.2.1.val % 2 = 1 <;> by_cases p2 : t'.1.1.2.1.val % 2 = 1
      · rw [ite_eq_left p1, ite_eq_left p2] at h3
        omega
      · rw [ite_eq_left p1, ite_eq_right p2] at h3
        omega
      · rw [ite_eq_right p1, ite_eq_left p2] at h3
        omega
      · rw [ite_eq_right p1, ite_eq_right p2] at h3
        omega
    exact Subtype.ext (jordanBasis_ext_iff.mpr ⟨Fin.ext h2, hi, by omega⟩)
  have hcoord : ∀ x : JordanBasis r q, (π x).1.1.val = x.1.1.val ∧
      (π x).1.2.1.val = x.1.2.1.val ∧ (x.1.2.1.val % 2 = 1 → weight (π x) = weight x) ∧
      (¬x.1.2.1.val % 2 = 1 → weight (π x) = -1 - weight x) := by
    intro x
    by_cases p : x.1.2.1.val % 2 = 1
    · rw [hπ1 x p]
      exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd p h⟩
    · rw [hπ2 x p]
      exact ⟨congrArg Fin.val (reflection_coord x).1, (reflection_coord x).2.1,
        fun h => absurd h p, fun _ => weight_reflection x⟩
  exact card_le_rank_of_lowerTriangular (weightPreservingMatrix r q F - negOddBlockProjection r q F)
    (fun t : {x : JordanBasis r q // weight x < 0} => π t.1) (fun t => π t.1) β hinj
    (fun t => by
      have ht := t.2
      obtain ⟨d1, d2, d3, d4⟩ := hcoord t.1
      rw [weightPreservingMatrix_sub_negOddBlockProjection_apply]
      by_cases p : t.1.1.2.1.val % 2 = 1
      · have hw := d3 p
        split_ifs <;> first | exact one_ne_zero | exact neg_ne_zero.mpr one_ne_zero | omega
      · have hw := d4 p
        split_ifs <;> first | exact one_ne_zero | exact neg_ne_zero.mpr one_ne_zero | omega)
    (fun t t' h => by
      have ht := t.2
      have ht' := t'.2
      obtain ⟨d1, d2, d3, d4⟩ := hcoord t.1
      obtain ⟨d1', d2', d3', d4'⟩ := hcoord t'.1
      rw [weightPreservingMatrix_sub_negOddBlockProjection_apply] at h
      rw [hβ, hβ]
      simp only [Prod.Lex.toLex_le_toLex]
      by_cases p : t.1.1.2.1.val % 2 = 1 <;> by_cases p' : t'.1.1.2.1.val % 2 = 1
      · rw [ite_eq_left p, ite_eq_left p']
        have := d3 p
        have := d3' p'
        split_ifs at h <;> first | exact absurd rfl h | omega
      · rw [ite_eq_left p, ite_eq_right p']
        have := d3 p
        have := d4' p'
        split_ifs at h <;> first | exact absurd rfl h | omega
      · rw [ite_eq_right p, ite_eq_left p']
        have := d4 p
        have := d3' p'
        split_ifs at h <;> first | exact absurd rfl h | omega
      · rw [ite_eq_right p, ite_eq_right p']
        have := d4 p
        have := d4' p'
        split_ifs at h <;> first | exact absurd rfl h | omega)

theorem rank_weightPreservingMatrix_sub_negOddBlockProjection :
    (weightPreservingMatrix r q F - negOddBlockProjection r q F).rank =
      Fintype.card {x : JordanBasis r q // weight x < 0} :=
  le_antisymm rank_weightPreservingMatrix_sub_negOddBlockProjection_le
    card_negativeWeight_le_rank_weightPreservingMatrix_sub_negOddBlockProjection

end B0099

