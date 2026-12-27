module

public import B0073.Statements.Main
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0073

def coordinate {F : Type*} [Zero F] {k : ℕ} (v : Fin (k + 1) → F) (i : ℕ) : F :=
  if h : i < k + 1 then v ⟨i, h⟩ else 0

def IsIncident {F : Type*} [Field F] (k : ℕ) (l r : ℕ → F) : Prop :=
  ∀ i, 2 ≤ i → i ≤ k → l i + r i =
    if i % 4 = 2 ∨ i % 4 = 3 then r 0 * l (i - 2) else l 0 * r (i - 2)

abbrev LazebnikUstimenkoVertex (F : Type*) [Field F] (k : ℕ) :=
  {l : Fin (k + 1) → F // coordinate l 1 = coordinate l 2} ⊕
    {r : Fin (k + 1) → F // coordinate r 1 = 0}

def lazebnikUstimenko (F : Type*) [Field F] (k : ℕ) : SimpleGraph (LazebnikUstimenkoVertex F k) :=
  SimpleGraph.fromRel fun
    | .inl l, .inr r => IsIncident k (coordinate l.1) (coordinate r.1)
    | _, _ => False

variable {F : Type*} [Field F]

theorem eq_of_isIncident_right {k : ℕ} {l r r' : ℕ → F} (hr : r 1 = 0) (hr' : r' 1 = 0)
    (h : IsIncident k l r) (h' : IsIncident k l r') (h0 : r 0 = r' 0) :
    ∀ t, t ≤ k → r t = r' t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    match t with
    | 0 => exact h0
    | 1 => rw [hr, hr']
    | t + 2 =>
      have e := h (t + 2) (by omega) ht
      have e' := h' (t + 2) (by omega) ht
      have hrt := ih t (by omega) (by omega)
      rw [Nat.add_sub_cancel] at e e'
      split_ifs at e e'
      · rw [h0] at e
        linear_combination e - e'
      · rw [hrt] at e
        linear_combination e - e'

theorem eq_of_isIncident_left {k : ℕ} (hk : 2 ≤ k) {l l' r : ℕ → F} (hl : l 1 = l 2)
    (hl' : l' 1 = l' 2) (h : IsIncident k l r) (h' : IsIncident k l' r) (h0 : l 0 = l' 0) :
    ∀ t, t ≤ k → l t = l' t := by
  have h2 : l 2 = l' 2 := by
    have e := h 2 le_rfl hk
    have e' := h' 2 le_rfl hk
    norm_num at e e'
    rw [h0] at e
    linear_combination e - e'
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    match t with
    | 0 => exact h0
    | 1 => rw [hl, hl', h2]
    | t + 2 =>
      have e := h (t + 2) (by omega) ht
      have e' := h' (t + 2) (by omega) ht
      have hlt := ih t (by omega) (by omega)
      rw [Nat.add_sub_cancel] at e e'
      split_ifs at e e'
      · rw [hlt] at e
        linear_combination e - e'
      · rw [h0] at e
        linear_combination e - e'

def IsColorInjectiveHom (k : ℕ) (fL fR : (ℕ → F) → ℕ → F) : Prop :=
  (∀ l, l 1 = l 2 → fL l 1 = fL l 2) ∧ (∀ r, r 1 = 0 → fR r 1 = 0) ∧
    (∀ l r, l 1 = l 2 → r 1 = 0 → IsIncident k l r → IsIncident k (fL l) (fR r)) ∧
    (∀ l l', l 0 ≠ l' 0 → fL l 0 ≠ fL l' 0) ∧ ∀ r r', r 0 ≠ r' 0 → fR r 0 ≠ fR r' 0

theorem IsColorInjectiveHom.comp {k : ℕ} {fL fR gL gR : (ℕ → F) → ℕ → F}
    (hf : IsColorInjectiveHom k fL fR) (hg : IsColorInjectiveHom k gL gR) :
    IsColorInjectiveHom k (gL ∘ fL) (gR ∘ fR) :=
  ⟨fun l h => hg.1 _ (hf.1 l h), fun r h => hg.2.1 _ (hf.2.1 r h),
    fun l r hl hr h => hg.2.2.1 _ _ (hf.1 l hl) (hf.2.1 r hr) (hf.2.2.1 l r hl hr h),
    fun l l' h => hg.2.2.2.1 _ _ (hf.2.2.2.1 l l' h),
    fun r r' h => hg.2.2.2.2 _ _ (hf.2.2.2.2 r r' h)⟩

end B0073
