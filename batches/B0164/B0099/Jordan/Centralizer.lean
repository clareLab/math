module

public import B0099.Jordan.Basic

@[expose] public section

namespace B0099

variable {r q : ℕ} {F : Type*} [Field F] {C : Matrix (JordanBasis r q) (JordanBasis r q) F}

theorem position_le_of_commute (hC : jordanMatrix r q F * C = C * jordanMatrix r q F) :
    ∀ (s : ℕ) (x y : JordanBasis r q), y.1.2.2.val = s → C x y ≠ 0 → s ≤ x.1.2.2.val := by
  intro s
  induction s with
  | zero => exact fun _ _ _ _ => Nat.zero_le _
  | succ s ih =>
    intro x y hy hne
    obtain ⟨y', h1, h2, h3⟩ := exists_pred (x := y) (by omega)
    have hrel := congrFun (congrFun hC x) y'
    rw [mul_jordanMatrix_apply_of_succ _ x ⟨h1.symm, h2.symm, by omega⟩] at hrel
    by_cases ht : 1 ≤ x.1.2.2.val
    · obtain ⟨x', g1, g2, g3⟩ := exists_pred ht
      rw [jordanMatrix_mul_apply_of_pred _ ⟨g1, g2, g3⟩] at hrel
      have := ih x' y' (by omega) (by rw [hrel]; exact hne)
      omega
    · rw [jordanMatrix_mul_apply_of_zero _ (by omega)] at hrel
      exact absurd hrel.symm hne

theorem position_add_le_of_commute (hC : jordanMatrix r q F * C = C * jordanMatrix r q F) :
    ∀ (d : ℕ) (x y : JordanBasis r q), 2 * (y.1.2.1.val + 1) = y.1.2.2.val + 1 + d →
      C x y ≠ 0 → y.1.2.2.val + 2 * (x.1.2.1.val + 1) ≤ x.1.2.2.val + 2 * (y.1.2.1.val + 1) := by
  intro d
  induction d with
  | zero =>
    intro x y hy hne
    have hx := x.2
    by_contra hlt
    obtain ⟨x', g1, g2, g3⟩ := exists_succ (x := x) (by omega)
    have hrel := congrFun (congrFun hC x') y
    rw [jordanMatrix_mul_apply_of_pred _ ⟨g1.symm, g2.symm, by omega⟩,
      mul_jordanMatrix_apply_of_last _ _ (by omega)] at hrel
    exact hne hrel
  | succ d ih =>
    intro x y hy hne
    have hx := x.2
    have hy' := y.2
    by_cases hs : x.1.2.2.val + 1 < 2 * (x.1.2.1.val + 1)
    · obtain ⟨x', g1, g2, g3⟩ := exists_succ hs
      obtain ⟨y', h1, h2, h3⟩ := exists_succ (x := y) (by omega)
      have hrel := congrFun (congrFun hC x') y
      rw [jordanMatrix_mul_apply_of_pred _ ⟨g1.symm, g2.symm, by omega⟩,
        mul_jordanMatrix_apply_of_succ _ _ ⟨h1, h2, h3⟩] at hrel
      have := ih x' y' (by omega) (by rw [← hrel]; exact hne)
      omega
    · omega

theorem weight_le_of_commute (hC : jordanMatrix r q F * C = C * jordanMatrix r q F)
    {x y : JordanBasis r q} (h : C x y ≠ 0) :
    weight y ≤ weight x ∧
      (weight x = weight y → x.1.2.1.val = y.1.2.1.val ∧ x.1.2.2.val = y.1.2.2.val) := by
  have hy := y.2
  have h1 := position_le_of_commute hC _ x y rfl h
  have h2 := position_add_le_of_commute hC (2 * (y.1.2.1.val + 1) - y.1.2.2.val - 1) x y
    (by omega) h
  rw [weight_eq, weight_eq]
  exact ⟨by omega, fun h3 => ⟨by omega, by omega⟩⟩

theorem eq_of_commute_of_position (hC : jordanMatrix r q F * C = C * jordanMatrix r q F) :
    ∀ (t : ℕ) (x y x₀ y₀ : JordanBasis r q), x.1.2.2.val = t → y.1.2.2.val = t →
      x.1.2.1.val = y.1.2.1.val → x₀.1.1 = x.1.1 → x₀.1.2.1.val = x.1.2.1.val →
      x₀.1.2.2.val = 0 → y₀.1.1 = y.1.1 → y₀.1.2.1.val = y.1.2.1.val → y₀.1.2.2.val = 0 →
      C x y = C x₀ y₀ := by
  intro t
  induction t with
  | zero =>
    intro x y x₀ y₀ hx hy _ a1 a2 a3 b1 b2 b3
    rw [jordanBasis_ext_iff.mpr ⟨a1, a2, by omega⟩, jordanBasis_ext_iff.mpr ⟨b1, b2, by omega⟩]
  | succ t ih =>
    intro x y x₀ y₀ hx hy hxy a1 a2 a3 b1 b2 b3
    have hy' := y.2
    obtain ⟨x', g1, g2, g3⟩ := exists_pred (x := x) (by omega)
    obtain ⟨y', h1, h2, h3⟩ := exists_pred (x := y) (by omega)
    have hrel := congrFun (congrFun hC x) y'
    rw [jordanMatrix_mul_apply_of_pred _ ⟨g1, g2, g3⟩,
      mul_jordanMatrix_apply_of_succ _ x ⟨h1.symm, h2.symm, by omega⟩] at hrel
    rw [← hrel]
    exact ih x' y' x₀ y₀ (by omega) (by omega) (by omega) (a1.trans g1.symm) (by omega) a3
      (b1.trans h1.symm) (by omega) b3

end B0099
