module

public import B0082.Group.Transvection
public import Mathlib.Data.List.Chain

@[expose] public section

namespace B0128

open B0082

open scoped Polynomial
open Matrix

variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def letterProduct (l : List (Bool × F)) : Matrix (Fin 2) (Fin 2) F[X] :=
  (l.map fun x => factor x.1 x.2).prod

def letterTypes (l : List (Bool × F)) : List Bool :=
  (l.filter fun x => x.2 ≠ 0).map Prod.fst

omit [DecidableEq F] in
theorem letterProduct_append (l₁ l₂ : List (Bool × F)) :
    letterProduct (l₁ ++ l₂) = letterProduct l₁ * letterProduct l₂ := by
  simp [letterProduct, List.map_append, List.prod_append]

omit [DecidableEq F] in
theorem letterProduct_nil : letterProduct ([] : List (Bool × F)) = 1 := rfl

omit [DecidableEq F] in
theorem letterProduct_cons (x : Bool × F) (l : List (Bool × F)) :
    letterProduct (x :: l) = factor x.1 x.2 * letterProduct l := by
  simp [letterProduct]

theorem letterTypes_append (l₁ l₂ : List (Bool × F)) :
    letterTypes (l₁ ++ l₂) = letterTypes l₁ ++ letterTypes l₂ := by
  simp [letterTypes, List.filter_append, List.map_append]

theorem letterTypes_singleton_zero (τ : Bool) : letterTypes [(τ, (0 : F))] = [] := by
  simp [letterTypes]

theorem letterTypes_singleton_ne {τ : Bool} {c : F} (hc : c ≠ 0) :
    letterTypes [(τ, c)] = [τ] := by
  simp [letterTypes, hc]

theorem letterProduct_coeff :
    ∀ l : List (Bool × F), (letterTypes l).IsChain (· ≠ ·) →
      (∀ k, (letterTypes l).length < k → ∀ a b, (letterProduct l a b).coeff k = 0) ∧
      ((letterTypes l).length = 0 → letterProduct l = 1) ∧
      ∀ τ, (letterTypes l).getLast? = some τ → ∃ κ : F, κ ≠ 0 ∧ ∃ r : Fin 2, ∀ a b,
        (letterProduct l a b).coeff (letterTypes l).length =
          if a = r ∧ b = factorCol τ then κ else 0 := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨fun k hk a b => ?_, fun _ => rfl, fun τ hτ => by simp [letterTypes] at hτ⟩
    exact coeff_one_matrix a b k (by simp [letterTypes] at hk; omega)
  | append_singleton l x ih =>
    intro hl
    obtain ⟨τx, cx⟩ := x
    have hP : letterProduct (l ++ [(τx, cx)]) = letterProduct l * factor τx cx := by
      rw [letterProduct_append]
      simp [letterProduct]
    by_cases hc : cx = 0
    · have hT : letterTypes (l ++ [(τx, cx)]) = letterTypes l := by
        rw [letterTypes_append, hc, letterTypes_singleton_zero, List.append_nil]
      rw [hT] at hl ⊢
      rw [hP, hc, factor_zero, Matrix.mul_one]
      exact ih hl
    · have hT : letterTypes (l ++ [(τx, cx)]) = letterTypes l ++ [τx] := by
        rw [letterTypes_append, letterTypes_singleton_ne hc]
      rw [hT] at hl ⊢
      have hl' := hl.left_of_append
      obtain ⟨ih1, ih2, ih3⟩ := ih hl'
      have hstep : ∀ k a b, ((letterProduct l * factor τx cx) a b).coeff (k + 1) =
          ((letterProduct l) a b).coeff (k + 1) +
            if b = factorCol τx then cx * ((letterProduct l) a (factorRow τx)).coeff k
            else 0 := fun k a b => coeff_mul_factor _ _ _ _ _ _
      rw [hP, List.length_append, List.length_singleton]
      refine ⟨fun k hk a b => ?_, fun h => absurd h (by omega), fun τ hτ => ?_⟩
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [hstep, ih1 (k' + 1) (by omega), ih1 k' (by omega)]
        simp
      · rw [List.getLast?_concat] at hτ
        have hτx : τx = τ := Option.some.inj hτ
        subst hτx
        rcases Nat.eq_zero_or_pos (letterTypes l).length with h0 | hpos
        · refine ⟨cx, hc, factorRow τx, fun a b => ?_⟩
          rw [hstep, ih1 ((letterTypes l).length + 1) (by omega), ih2 h0, h0, zero_add]
          by_cases ha : a = factorRow τx
          · subst ha
            by_cases hb : b = factorCol τx
            · subst hb
              simp
            · simp [hb]
          · simp [ha, one_apply_ne ha]
        · obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, (letterTypes l).getLast? = some τ₀ := by
            cases hlt : (letterTypes l).getLast? with
            | none =>
              rw [List.getLast?_eq_none_iff] at hlt
              rw [hlt] at hpos
              simp at hpos
            | some τ₀ => exact ⟨τ₀, rfl⟩
          obtain ⟨κ, hκ, r, hr⟩ := ih3 τ₀ hτ₀
          have hne : τ₀ ≠ τx := (List.isChain_append.1 hl).2.2 τ₀ (by simp [hτ₀]) τx (by simp)
          refine ⟨cx * κ, mul_ne_zero hc hκ, r, fun a b => ?_⟩
          rw [hstep, ih1 ((letterTypes l).length + 1) (by omega), hr,
            factorRow_eq_factorCol hne, zero_add]
          by_cases ha : a = r
          · subst ha
            by_cases hb : b = factorCol τx
            · subst hb
              simp
            · simp [hb]
          · simp [ha]

theorem le_length_letterTypes (l : List (Bool × F)) (hl : (letterTypes l).IsChain (· ≠ ·))
    (hpos : 0 < (letterTypes l).length) (m : ℕ)
    (hW : ∀ k < m, ∀ a b, (letterProduct l a b).coeff k =
      ((1 : Matrix (Fin 2) (Fin 2) F[X]) a b).coeff k) :
    m ≤ (letterTypes l).length := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, _, h3⟩ := letterProduct_coeff l hl
  obtain ⟨τ, hτ⟩ : ∃ τ, (letterTypes l).getLast? = some τ := by
    cases hlt' : (letterTypes l).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at hlt'
      rw [hlt'] at hpos
      simp at hpos
    | some τ => exact ⟨τ, rfl⟩
  obtain ⟨κ, hκ, r, hr⟩ := h3 τ hτ
  have h := hW _ hlt r (factorCol τ)
  rw [hr, ite_eq_left ⟨rfl, rfl⟩, coeff_one_matrix _ _ _ (by omega)] at h
  exact hκ h

end B0128
