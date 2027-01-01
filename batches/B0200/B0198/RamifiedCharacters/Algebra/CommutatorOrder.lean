module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

variable {Q A : Type} [Group Q] [AddCommGroup A] (w : Q → Q → A)
  (hw : ∀ g h t, w g h + w (g * h) t = w h t + w g (h * t))

include hw

theorem cocycle_commutator_mul (a b c : Q) (ha : Commute a c) (hb : Commute b c) :
    w (a * b) c - w c (a * b) = (w a c - w c a) + (w b c - w c b) := by
  have h := hw a c b
  rw [← hb.eq, ha.eq] at h
  have e₁ : w (a * b) c = w b c + w a (b * c) - w a b :=
    eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hw a b c)
  have e₂ : w c (a * b) = w c a + w (c * a) b - w a b :=
    eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (hw c a b).symm)
  have e₃ : w (c * a) b = w c b + w a (b * c) - w a c :=
    eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact h)
  rw [e₁, e₂, e₃]
  abel

theorem cocycle_commutator_pow (a b : Q) (h : Commute a b) (i : ℕ) :
    w (a ^ i) b - w b (a ^ i) = i • (w a b - w b a) := by
  induction i with
  | zero =>
    have e := cocycle_commutator_mul w hw 1 a b (Commute.one_left b) h
    rw [pow_zero, zero_smul]
    exact add_right_cancel (e.symm.trans (by rw [one_mul, zero_add]))
  | succ i ih =>
    rw [pow_succ, cocycle_commutator_mul w hw _ _ _ (h.pow_left i) h, ih, succ_nsmul]

theorem cocycle_commutator_kill (a b : Q) (h : Commute a b) (i r : ℕ)
    (e : r • (w b a - w a b) = 0) : r • (w b (a ^ i) - w (a ^ i) b) = 0 := by
  rw [← neg_sub, cocycle_commutator_pow w hw _ _ h, ← smul_neg, neg_sub,
    smul_comm r, e, smul_zero]

omit hw in
theorem commutator_order : Statements.CommutatorOrder := by
  intro Q A _ _ w hw x y t s h hi hj hl r
  obtain ⟨l, el⟩ := hl
  have hs : Commute x s := by
    have e := h.eq
    rw [el, ← mul_assoc, ((Commute.refl x).pow_right l).eq, mul_assoc, mul_assoc] at e
    exact mul_left_cancel e
  have eq : w y x - w x y = w s x - w x s := by
    rw [el, cocycle_commutator_mul w hw _ _ _ ((Commute.refl x).pow_left l) hs.symm,
      cocycle_commutator_pow w hw _ _ (Commute.refl x), sub_self, smul_zero, zero_add]
  rw [eq]
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  constructor
  · rw [hi]
    exact cocycle_commutator_kill w hw _ _ hs i r
  have ht : Commute t s := hi.symm ▸ hs.pow_left i
  rw [hj]
  exact cocycle_commutator_kill w hw _ _ ht j r

end B0198.RamifiedCharacters
