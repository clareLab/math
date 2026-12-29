module

public import B0182.Stability.Normalization
public import B0182.Stability.Integration

@[expose] public section

namespace B0182

open Finset B0057 B0057.Statements Real
open scoped BigOperators ComplexConjugate

section Markov

variable {V : Type*} [AddCommGroup V] [Fintype V]

theorem card_lt_two_mul_card_filter (g : V → ℝ) (hg : ∀ a, g a ≤ 1) {η δ : ℝ} (hη : 0 < η)
    (hδ : 4 * δ ≤ η) (hE : 1 - δ ≤ 𝔼 a, g a) :
    Fintype.card V < 2 * (univ.filter fun a => 1 - η ≤ g a).card := by
  classical
  set A := univ.filter fun a => 1 - η ≤ g a
  set B := univ.filter fun a => ¬ (1 - η ≤ g a)
  have hcard : A.card + B.card = Fintype.card V :=
    Finset.card_filter_add_card_filter_not _
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hsumg : ∑ a, g a = Fintype.card V * 𝔼 a, g a := by
    rw [Fintype.expect_eq_sum_div_card]
    field_simp
  have hsum : (B.card : ℝ) * η ≤ ∑ a, (1 - g a) := by
    calc (B.card : ℝ) * η = ∑ _a ∈ B, η := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ B, (1 - g a) := sum_le_sum fun a ha => by
          have := (mem_filter.1 ha).2
          push Not at this
          linarith
      _ ≤ ∑ a, (1 - g a) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => by
          linarith [hg a]
  have hsum' : ∑ a, (1 - g a) ≤ Fintype.card V * δ := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, hsumg]
    nlinarith
  have hB : (B.card : ℝ) ≤ Fintype.card V / 4 := by
    have h1 : (B.card : ℝ) * η ≤ (Fintype.card V / 4) * η := by nlinarith
    exact le_of_mul_le_mul_right h1 hη
  have hcardR : (A.card : ℝ) + B.card = Fintype.card V := by exact_mod_cast hcard
  have : (Fintype.card V : ℝ) < 2 * A.card := by linarith
  exact_mod_cast this

theorem norm_sub_toCircle_neg_mul {A B : ℂ} (hB : ‖B‖ = 1) (q : UnitAddCircle) :
    ‖B - (AddCircle.toCircle (-q) : ℂ) * A‖ = ‖A * conj B - (AddCircle.toCircle q : ℂ)‖ := by
  have hEE : (AddCircle.toCircle q : ℂ) * (AddCircle.toCircle (-q) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← AddCircle.toCircle_add, add_neg_cancel, AddCircle.toCircle_zero,
      Circle.coe_one]
  have hBB : conj B * B = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hB]
    norm_num
  have e : A * conj B - (AddCircle.toCircle q : ℂ) =
      -(conj B * (AddCircle.toCircle q : ℂ)) * (B - (AddCircle.toCircle (-q) : ℂ) * A) := by
    linear_combination (AddCircle.toCircle q : ℂ) * hBB - (A * conj B) * hEE
  rw [e, norm_mul, norm_neg, norm_mul, Complex.norm_conj, hB, norm_toCircle, one_mul, one_mul]

end Markov

theorem exists_isNonclassicalPoly_of_gowersAvg : ∀ (d : ℕ) {ε : ℝ}, 0 < ε →
    ∃ δ : ℝ, δ = B0182.Statements.stabilityThreshold d ε ∧ 0 < δ ∧
      ∀ (V : Type) [AddCommGroup V] [Fintype V] (u : V → ℂ),
      (∀ x, ‖u x‖ ≤ 1) → 1 - δ ≤ (gowersAvg (d + 1) u).re →
        ∃ P : V → UnitAddCircle, IsNonclassicalPoly d P ∧
          𝔼 x, ‖u x - (AddCircle.toCircle (P x) : ℂ)‖ ≤ ε
  | 0, ε, hε => exists_isNonclassicalPoly_zero hε
  | d + 1, ε, hε => by
    set ε₁ : ℝ := min (ε ^ 2 / 224) ((1 / 2 : ℝ) ^ d / 8) with hε₁def
    have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
    obtain ⟨η, hηeq, hη, hIH⟩ := exists_isNonclassicalPoly_of_gowersAvg d hε₁
    set C : ℝ := 1 + 2 ^ (d + 2) with hCdef
    have hC : 0 < C := by positivity
    refine ⟨min (ε / 2) (η / (4 * C)),
      congrArg (fun z : ℝ => min (ε / 2) (z / (4 * C))) hηeq,
      lt_min (by positivity) (by positivity),
      fun V _ _ u hu hA => ?_⟩
    set δ := min (ε / 2) (η / (4 * C)) with hδdef
    obtain ⟨v, hv1, huv, hAv⟩ := exists_unit_approx (s := d + 2) hu hA
    have hv1' : ∀ y, ‖v y‖ ≤ 1 := fun y => (hv1 y).le
    set g : V → ℝ := fun a => (gowersAvg (d + 1) (mulDeriv a v)).re with hgdef
    have hg1 : ∀ a, g a ≤ 1 := fun a =>
      (Complex.re_le_norm _).trans
        (norm_gowersAvg_le_one _ fun x => norm_mulDeriv_le_one a v hv1' x)
    have hEg : 1 - C * δ ≤ 𝔼 a, g a := by
      have e : (gowersAvg (d + 2) v).re = 𝔼 a, g a := by
        rw [gowersAvg_succ, Complex.re_expect]
      rw [← e]
      exact hAv
    have hCδ : 4 * (C * δ) ≤ η := by
      have h1 : δ ≤ η / (4 * C) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hcard := card_lt_two_mul_card_filter g hg1 hη hCδ hEg
    set A := univ.filter fun a => 1 - η ≤ g a with hAdef
    have hQ : ∀ a ∈ A, ∃ Q : V → UnitAddCircle, IsNonclassicalPoly d Q ∧
        𝔼 x, ‖mulDeriv a v x - (AddCircle.toCircle (Q x) : ℂ)‖ ≤ ε₁ := fun a ha =>
      hIH V (mulDeriv a v) (norm_mulDeriv_le_one a v hv1') (mem_filter.1 ha).2
    choose Q hQpoly hQapp using hQ
    have hR1 : ∀ a (ha : a ∈ A),
        𝔼 x, ‖v (x + a) - (AddCircle.toCircle (-Q a ha x) : ℂ) * v x‖ ≤ ε₁ := fun a ha => by
      refine le_trans (le_of_eq (expect_congr rfl fun x _ => ?_)) (hQapp a ha)
      rw [norm_sub_toCircle_neg_mul (hv1 (x + a))]
      rfl
    choose a ha b hb hab using fun h => exists_add_eq_of_card_lt hcard h
    set R : V → V → UnitAddCircle := fun h x =>
      -Q (b h) (hb h) (x + a h) + -Q (a h) (ha h) x with hRdef
    have hRpoly : ∀ h, IsNonclassicalPoly d (R h) := fun h =>
      (isNonclassicalPoly_neg ((hQpoly _ _).comp_add (AddMonoidHom.id V) (a h))).add
        (isNonclassicalPoly_neg (hQpoly _ _))
    have hRapp : ∀ h, 𝔼 x, ‖v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x‖ ≤ 2 * ε₁ :=
      fun h => by
        have hpt : ∀ x, ‖v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x‖ ≤
            ‖v (x + a h + b h) -
              (AddCircle.toCircle (-Q (b h) (hb h) (x + a h)) : ℂ) * v (x + a h)‖ +
            ‖v (x + a h) - (AddCircle.toCircle (-Q (a h) (ha h) x) : ℂ) * v x‖ := fun x => by
          have hx : x + h = x + a h + b h := by rw [add_assoc, hab h]
          have e : v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x =
              (v (x + a h + b h) -
                (AddCircle.toCircle (-Q (b h) (hb h) (x + a h)) : ℂ) * v (x + a h)) +
              (AddCircle.toCircle (-Q (b h) (hb h) (x + a h)) : ℂ) *
                (v (x + a h) - (AddCircle.toCircle (-Q (a h) (ha h) x) : ℂ) * v x) := by
            rw [hx]
            simp only [hRdef, AddCircle.toCircle_add, Circle.coe_mul]
            ring
          rw [e]
          refine (norm_add_le _ _).trans ?_
          rw [norm_toCircle_mul]
        calc 𝔼 x, ‖v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x‖
            ≤ 𝔼 x, (‖v (x + a h + b h) -
                (AddCircle.toCircle (-Q (b h) (hb h) (x + a h)) : ℂ) * v (x + a h)‖ +
              ‖v (x + a h) - (AddCircle.toCircle (-Q (a h) (ha h) x) : ℂ) * v x‖) :=
              expect_le_expect fun x _ => hpt x
          _ = 𝔼 x, ‖v (x + b h) - (AddCircle.toCircle (-Q (b h) (hb h) x) : ℂ) * v x‖ +
              𝔼 x, ‖v (x + a h) - (AddCircle.toCircle (-Q (a h) (ha h) x) : ℂ) * v x‖ := by
              rw [expect_add_distrib, expect_add_right (fun y => ‖v (y + b h) -
                (AddCircle.toCircle (-Q (b h) (hb h) y) : ℂ) * v y‖) (a h)]
          _ ≤ ε₁ + ε₁ := add_le_add (hR1 _ _) (hR1 _ _)
          _ = 2 * ε₁ := by ring
    have hβ : 3 * (2 * ε₁) < (1 / 2 : ℝ) ^ d := by
      have h1 : ε₁ ≤ (1 / 2 : ℝ) ^ d / 8 := min_le_right _ _
      have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
      linarith
    obtain ⟨P, hP, hPapp⟩ := exists_isNonclassicalPoly_succ_of_approx hv1 (by positivity) hβ R
      hRpoly hRapp
    refine ⟨P, hP, ?_⟩
    have hsq : Real.sqrt (7 * (2 * ε₁)) ≤ ε / 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      have h1 : ε₁ ≤ ε ^ 2 / 224 := min_le_left _ _
      nlinarith
    have hδ2 : δ ≤ ε / 2 := min_le_left _ _
    calc 𝔼 x, ‖u x - (AddCircle.toCircle (P x) : ℂ)‖
        ≤ 𝔼 x, (‖u x - v x‖ + ‖v x - (AddCircle.toCircle (P x) : ℂ)‖) :=
          expect_le_expect fun x _ => norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = 𝔼 x, ‖u x - v x‖ + 𝔼 x, ‖v x - (AddCircle.toCircle (P x) : ℂ)‖ :=
          expect_add_distrib _ _ _
      _ ≤ ε := by linarith

end B0182
