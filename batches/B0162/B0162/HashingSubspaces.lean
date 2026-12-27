module

public import B0162.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0162

open Finset Module

variable {n : ℕ}

theorem finite_submodule : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  Finite.of_injective (fun S : Submodule (ZMod 2) (Fin n → ZMod 2) => (S : Set (Fin n → ZMod 2)))
    SetLike.coe_injective

theorem card_linearIndependent_span_eq {t : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hU : finrank (ZMod 2) U = t) :
    Nat.card {B : Fin t → Fin n → ZMod 2 //
      LinearIndependent (ZMod 2) B ∧ Submodule.span (ZMod 2) (Set.range B) = U} =
      ∏ i : Fin t, (2 ^ t - 2 ^ (i : ℕ)) := by
  have e : {B : Fin t → Fin n → ZMod 2 //
      LinearIndependent (ZMod 2) B ∧ Submodule.span (ZMod 2) (Set.range B) = U} ≃
      {s : Fin t → U // LinearIndependent (ZMod 2) s} :=
    { toFun := fun B => ⟨fun i => ⟨B.1 i, B.2.2.le (Submodule.subset_span ⟨i, rfl⟩)⟩,
        LinearIndependent.of_comp U.subtype (by simpa [Function.comp_def] using B.2.1)⟩
      invFun := fun s => ⟨U.subtype ∘ s.1, s.2.map' U.subtype (Submodule.ker_subtype U), by
        have htop := s.2.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hU])
        rw [Set.range_comp, Submodule.span_image, htop, Submodule.map_top,
          Submodule.range_subtype]⟩
      left_inv := fun B => Subtype.ext (funext fun i => rfl)
      right_inv := fun s => Subtype.ext (funext fun i => Subtype.ext rfl) }
  rw [Nat.card_congr e, card_linearIndependent (by rw [hU]), hU, ZMod.card]

theorem finrank_span_of_linearIndependent {t : ℕ} {B : Fin t → Fin n → ZMod 2}
    (hB : LinearIndependent (ZMod 2) B) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) = t := by
  rw [finrank_span_eq_card hB, Fintype.card_fin]

theorem card_linearIndependent_filter (t : ℕ) (Pr : Submodule (ZMod 2) (Fin n → ZMod 2) → Prop) :
    Nat.card {B : Fin t → Fin n → ZMod 2 //
      LinearIndependent (ZMod 2) B ∧ Pr (Submodule.span (ZMod 2) (Set.range B))} =
      Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = t ∧ Pr U} *
        ∏ i : Fin t, (2 ^ t - 2 ^ (i : ℕ)) := by
  classical
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) := finite_submodule
  have : Fintype (Submodule (ZMod 2) (Fin n → ZMod 2)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  set f : (Fin t → Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2) :=
    fun B => Submodule.span (ZMod 2) (Set.range B)
  have hmaps : ((univ.filter fun B : Fin t → Fin n → ZMod 2 =>
      LinearIndependent (ZMod 2) B ∧ Pr (f B)) : Set _).MapsTo f
      (univ.filter fun U : Submodule (ZMod 2) (Fin n → ZMod 2) =>
        finrank (ZMod 2) U = t ∧ Pr U) := by
    intro B hB
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hB ⊢
    exact ⟨finrank_span_of_linearIndependent hB.1, hB.2⟩
  rw [card_eq_sum_card_fiberwise hmaps, sum_const_nat]
  intro U hU
  simp only [mem_filter, mem_univ, true_and] at hU
  have h := card_linearIndependent_span_eq U hU.1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [← h, filter_filter]
  congr 1
  refine filter_congr fun B _ => ?_
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    rw [show f B = U from h2]
    exact hU.2

theorem prod_one_sub_ge {s : Finset ℕ} (a : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) fun i hi => h1 i (mem_insert_of_mem hi)
    have hj0 := h0 j (mem_insert_self j s)
    have hj1 := h1 j (mem_insert_self j s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    nlinarith

theorem sum_range_two_pow (k : ℕ) : ∑ i ∈ range k, (2 : ℝ) ^ i = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

theorem prod_one_sub_two_pow_ge {t : ℕ} (ht : t ≤ n) :
    (1 / 4 : ℝ) ≤ ∏ i ∈ range t, (1 - (2 : ℝ) ^ i / 2 ^ n) := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rcases t with _ | t
  · norm_num
  rw [prod_range_succ]
  have hlast : (2 : ℝ) ^ t / 2 ^ n ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]
    have : (2 : ℝ) ^ (t + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) ht
    rw [pow_succ] at this
    linarith
  have hfirst : (1 / 2 : ℝ) ≤ ∏ i ∈ range t, (1 - (2 : ℝ) ^ i / 2 ^ n) := by
    have hw := prod_one_sub_ge (s := range t) (fun i => (2 : ℝ) ^ i / 2 ^ n)
      (fun i _ => by positivity) (fun i hi => by
        rw [div_le_one hpos]
        exact pow_le_pow_right₀ (by norm_num) (by rw [mem_range] at hi; omega))
    have hs : ∑ i ∈ range t, (2 : ℝ) ^ i / 2 ^ n ≤ 1 / 2 := by
      rw [← sum_div, sum_range_two_pow]
      calc ((2 : ℝ) ^ t - 1) / 2 ^ n ≤ 2 ^ t / 2 ^ n := by gcongr; linarith
        _ ≤ 1 / 2 := hlast
    linarith
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  calc (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
    _ ≤ (∏ i ∈ range t, (1 - (2 : ℝ) ^ i / 2 ^ n)) * (1 - 2 ^ t / 2 ^ n) :=
        mul_le_mul hfirst (by linarith) h2 (h2.trans hfirst)

theorem two_pow_le_four_mul_prod {t : ℕ} (ht : t ≤ n) :
    (2 : ℝ) ^ (n * t) ≤ 4 * ∏ i ∈ range t, ((2 : ℝ) ^ n - 2 ^ i) := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have e : ∏ i ∈ range t, ((2 : ℝ) ^ n - 2 ^ i) =
      ∏ i ∈ range t, ((2 : ℝ) ^ n * (1 - 2 ^ i / 2 ^ n)) :=
    prod_congr rfl fun i _ => by field_simp
  rw [e, prod_mul_distrib, prod_const, card_range, ← pow_mul]
  have h := prod_one_sub_two_pow_ge ht
  have h2 : (0 : ℝ) < 2 ^ (n * t) := by positivity
  nlinarith

theorem two_pow_le_four_mul_card_linearIndependent {t : ℕ} (ht : t ≤ n) :
    2 ^ (n * t) ≤ 4 * Nat.card {B : Fin t → Fin n → ZMod 2 // LinearIndependent (ZMod 2) B} := by
  rw [card_linearIndependent (by rw [Module.finrank_fin_fun]; exact ht), Module.finrank_fin_fun,
    ZMod.card]
  have h := two_pow_le_four_mul_prod (n := n) ht
  rw [← Fin.prod_univ_eq_prod_range] at h
  have hc : ∀ i : Fin t, (((2 ^ n - 2 ^ (i : ℕ) : ℕ)) : ℝ) = (2 : ℝ) ^ n - 2 ^ (i : ℕ) := by
    intro i
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
    push_cast
    ring
  have : ((2 ^ (n * t) : ℕ) : ℝ) ≤ ((4 * ∏ i : Fin t, (2 ^ n - 2 ^ (i : ℕ)) : ℕ) : ℝ) := by
    push_cast [Nat.cast_prod, hc]
    exact h
  exact_mod_cast this

end B0162
