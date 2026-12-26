module

public import B0057.Construction
public import B0057.Gowers.Phase
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public section

namespace B0057

open Finset Statements
open scoped BigOperators ComplexConjugate Real

theorem coe_toCircle_toCircle (N : ℕ) [NeZero N] (a : ZMod N) :
    (AddCircle.toCircle (toCircle N a) : ℂ) = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, toCircle, AddCircle.toCircle_apply_mk]
  congr 2
  ring

theorem sum_toCircle_mul (N : ℕ) [NeZero N] (d : ZMod N) :
    ∑ ξ : ZMod N, (AddCircle.toCircle (toCircle N (ξ * d)) : ℂ) =
      if d = 0 then (N : ℂ) else 0 := by
  simp only [coe_toCircle_toCircle]
  rw [AddChar.sum_mulShift d (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

theorem sum_conj_mul_toCircle (N : ℕ) [NeZero N] (r r' : ZMod N) :
    ∑ ξ : ZMod N, conj (AddCircle.toCircle (toCircle N (ξ * r)) : ℂ) *
      (AddCircle.toCircle (toCircle N (ξ * r')) : ℂ) = if r = r' then (N : ℂ) else 0 := by
  have e : ∀ ξ : ZMod N, conj (AddCircle.toCircle (toCircle N (ξ * r)) : ℂ) *
      (AddCircle.toCircle (toCircle N (ξ * r')) : ℂ) =
        (AddCircle.toCircle (toCircle N (ξ * (r' - r))) : ℂ) := by
    intro ξ
    rw [mul_sub, toCircle_sub, coe_toCircle_sub, mul_comm]
  simp only [e]
  rw [sum_toCircle_mul]
  simp only [sub_eq_zero, eq_comm]

theorem one_le_card_mul_expect_eq {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [DecidableEq β] (u : α → β) :
    1 ≤ (Fintype.card β : ℝ) * 𝔼 x, 𝔼 x', if u x = u x' then (1 : ℝ) else 0 := by
  set w : β → ℝ := fun v => 𝔼 x, if u x = v then (1 : ℝ) else 0 with hw
  have hsum : ∑ v, w v = 1 := by
    rw [hw, ← Finset.expect_sum_comm]
    have : ∀ x : α, ∑ v, (if u x = v then (1 : ℝ) else 0) = 1 := fun x => by
      rw [sum_ite_eq]
      simp
    simp only [this, Fintype.expect_const]
  have hsq : 𝔼 x, 𝔼 x', (if u x = u x' then (1 : ℝ) else 0) = ∑ v, w v ^ 2 := by
    have : ∀ x x' : α, (if u x = u x' then (1 : ℝ) else 0) =
        ∑ v, (if u x = v then (1 : ℝ) else 0) * (if u x' = v then 1 else 0) := by
      intro x x'
      rw [sum_eq_single (u x)]
      · by_cases h : u x = u x' <;> simp [h, eq_comm]
      · intro v _ hv
        simp [Ne.symm hv]
      · intro h
        exact absurd (mem_univ _) h
    simp only [this, Finset.expect_sum_comm]
    rw [← Finset.expect_sum_comm]
    simp only [Finset.expect_sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [hw, sq, Finset.expect_mul_expect]
  rw [hsq]
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset β)) (f := w)
  rw [hsum, card_univ, one_pow] at this
  exact this

theorem exists_correlation {p n q : ℕ} [hp : Fact p.Prime] [NeZero q]
    (V : (Fin n → ZMod q) → ResidueTriple p) :
    ∃ (ξ : ZMod (p ^ 2)) (η : ZMod p), (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      ‖𝔼 x, (AddCircle.toCircle (phase p (V x)) : ℂ) *
        conj (AddCircle.toCircle (toCircle (p ^ 2) (V x).2.2 + toCircle (p ^ 2) (ξ * (V x).1) +
          toCircle p (η * (V x).2.1)) : ℂ)‖ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨A, hA⟩ : ∃ A : (Fin n → ZMod q) → ℂ, ∀ x,
      A x = (AddCircle.toCircle (toCircle p (secondDigit p (V x).1 * (V x).2.1)) : ℂ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ZMod (p ^ 2) → (Fin n → ZMod q) → ℂ, ∀ ξ x,
      e₁ ξ x = (AddCircle.toCircle (toCircle (p ^ 2) (ξ * (V x).1)) : ℂ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : ZMod p → (Fin n → ZMod q) → ℂ, ∀ η x,
      e₂ η x = (AddCircle.toCircle (toCircle p (η * (V x).2.1)) : ℂ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ZMod (p ^ 2) × ZMod p → ℂ, ∀ ζ,
      a ζ = 𝔼 x, A x * conj (e₁ ζ.1 x * e₂ ζ.2 x) := ⟨_, fun _ => rfl⟩
  have hint : ∀ (ξ : ZMod (p ^ 2)) (η : ZMod p) x,
      (AddCircle.toCircle (phase p (V x)) : ℂ) *
        conj (AddCircle.toCircle (toCircle (p ^ 2) (V x).2.2 + toCircle (p ^ 2) (ξ * (V x).1) +
          toCircle p (η * (V x).2.1)) : ℂ) = A x * conj (e₁ ξ x * e₂ η x) := by
    intro ξ η x
    rw [hA, he₁, he₂, phase, coe_toCircle_add, coe_toCircle_add, coe_toCircle_add, map_mul,
      map_mul, map_mul]
    have h1 := mul_conj_toCircle (toCircle (p ^ 2) (V x).2.2)
    linear_combination (AddCircle.toCircle (toCircle p (secondDigit p (V x).1 * (V x).2.1)) : ℂ) *
      conj (AddCircle.toCircle (toCircle (p ^ 2) (ξ * (V x).1)) : ℂ) *
      conj (AddCircle.toCircle (toCircle p (η * (V x).2.1)) : ℂ) * h1
  have hAA : ∀ x x', (V x).1 = (V x').1 → (V x).2.1 = (V x').2.1 → A x * conj (A x') = 1 := by
    intro x x' h1 h2
    rw [hA, hA, h1, h2]
    exact mul_conj_toCircle _
  have hχχ : ∀ x x', ∑ ζ : ZMod (p ^ 2) × ZMod p,
      conj (e₁ ζ.1 x * e₂ ζ.2 x) * (e₁ ζ.1 x' * e₂ ζ.2 x') =
      if (V x).1 = (V x').1 ∧ (V x).2.1 = (V x').2.1 then ((p : ℂ) ^ 3) else 0 := by
    intro x x'
    rw [Fintype.sum_prod_type]
    have e : ∀ (ξ : ZMod (p ^ 2)) (η : ZMod p),
        conj (e₁ ξ x * e₂ η x) * (e₁ ξ x' * e₂ η x') =
          (conj (e₁ ξ x) * e₁ ξ x') * (conj (e₂ η x) * e₂ η x') := fun ξ η => by
      rw [map_mul]
      ring
    have s1 : ∑ ξ : ZMod (p ^ 2), conj (e₁ ξ x) * e₁ ξ x' =
        if (V x).1 = (V x').1 then ((p ^ 2 : ℕ) : ℂ) else 0 := by
      simp only [he₁]
      exact sum_conj_mul_toCircle (p ^ 2) _ _
    have s2 : ∑ η : ZMod p, conj (e₂ η x) * e₂ η x' =
        if (V x).2.1 = (V x').2.1 then (p : ℂ) else 0 := by
      simp only [he₂]
      exact sum_conj_mul_toCircle p _ _
    simp only [e]
    rw [← sum_mul_sum, s1, s2]
    by_cases h1 : (V x).1 = (V x').1 <;> by_cases h2 : (V x).2.1 = (V x').2.1 <;>
      simp only [h1, h2, ↓reduceIte, and_self, and_false, false_and, mul_zero, zero_mul]
    push_cast
    ring
  have hpars : ∑ ζ, a ζ * conj (a ζ) = 𝔼 x, 𝔼 x',
      if (V x).1 = (V x').1 ∧ (V x).2.1 = (V x').2.1 then ((p : ℂ) ^ 3) else 0 := by
    have e : ∀ ζ : ZMod (p ^ 2) × ZMod p, a ζ * conj (a ζ) = 𝔼 x, 𝔼 x',
        (A x * conj (A x')) * (conj (e₁ ζ.1 x * e₂ ζ.2 x) * (e₁ ζ.1 x' * e₂ ζ.2 x')) := by
      intro ζ
      rw [ha, conj_expect, Finset.expect_mul_expect]
      refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun x' _ => ?_
      simp only [map_mul, Complex.conj_conj]
      ring
    simp only [e]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x' _ => ?_
    rw [← mul_sum, hχχ]
    split_ifs with h
    · rw [hAA x x' h.1 h.2, one_mul]
    · rw [mul_zero]
  have hnorm : ∑ ζ, ‖a ζ‖ ^ 2 = (p : ℝ) ^ 3 * 𝔼 x, 𝔼 x',
      if (fun x => ((V x).1, (V x).2.1)) x = (fun x => ((V x).1, (V x).2.1)) x' then (1 : ℝ)
        else 0 := by
    have h1 : ∀ ζ, ((‖a ζ‖ : ℝ) : ℂ) ^ 2 = a ζ * conj (a ζ) := fun ζ => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    apply Complex.ofReal_injective
    push_cast
    rw [sum_congr rfl fun ζ _ => h1 ζ, hpars, Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x' _ => ?_
    simp only [Prod.mk.injEq]
    split_ifs <;> simp
  have hge : 1 ≤ ∑ ζ, ‖a ζ‖ ^ 2 := by
    rw [hnorm]
    have := one_le_card_mul_expect_eq (fun x : Fin n → ZMod q => ((V x).1, (V x).2.1))
    rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
    push_cast at this
    calc (1 : ℝ) ≤ _ := this
      _ = _ := by ring
  have hc : ∑ _ζ : ZMod (p ^ 2) × ZMod p, (p : ℝ) ^ (-(3 : ℝ)) = 1 := by
    rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, ZMod.card, nsmul_eq_mul,
      Real.rpow_neg hp0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    rw [← pow_succ, mul_inv_cancel₀ (by positivity)]
  obtain ⟨ζ, -, hζ⟩ := Finset.exists_le_of_sum_le (s := univ) univ_nonempty
    (f := fun _ => (p : ℝ) ^ (-(3 : ℝ))) (g := fun ζ => ‖a ζ‖ ^ 2) (by rw [hc]; exact hge)
  refine ⟨ζ.1, ζ.2, ?_⟩
  have hrw : 𝔼 x, (AddCircle.toCircle (phase p (V x)) : ℂ) *
      conj (AddCircle.toCircle (toCircle (p ^ 2) (V x).2.2 + toCircle (p ^ 2) (ζ.1 * (V x).1) +
        toCircle p (ζ.2 * (V x).2.1)) : ℂ) = a ζ := by
    rw [ha]
    exact Finset.expect_congr rfl fun x _ => hint _ _ x
  rw [hrw]
  have h32 : ((p : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = (p : ℝ) ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  have h0 : 0 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hp0.le _
  rw [← h32] at hζ
  exact (pow_le_pow_iff_left₀ h0 (norm_nonneg _) two_ne_zero).1 hζ

end B0057
