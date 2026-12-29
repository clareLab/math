module

public import B0189.Bounds
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

@[expose] public section

noncomputable section

namespace B0189

open Statements

section Cells

variable {m n : ℕ} (D : Fin m → Fin n → ℤˣ)

abbrev SignCell := {t : Fin m × Fin n × ℤˣ × ℤˣ // t.2.2.1 * t.2.2.2 = D t.1 t.2.1}

def signCellEquiv : SignCell D ≃ Fin m × Fin n × ℤˣ where
  toFun t := (t.1.1, t.1.2.1, t.1.2.2.1)
  invFun s := ⟨(s.1, s.2.1, s.2.2, s.2.2⁻¹ * D s.1 s.2.1), mul_inv_cancel_left _ _⟩
  left_inv t := by
    obtain ⟨⟨i, j, a, b⟩, h⟩ := t
    simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]
    rw [← h, inv_mul_cancel_left]
  right_inv s := rfl

theorem card_signCell : Fintype.card (SignCell D) = 2 * m * n := by
  rw [Fintype.card_congr (signCellEquiv D)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_units_int]
  ring

theorem signCell_eq {s t : SignCell D} (h1 : s.1.1 = t.1.1) (h2 : s.1.2.1 = t.1.2.1)
    (h3 : s.1.2.2.1 = t.1.2.2.1) : s = t := (signCellEquiv D).injective (by
  simp only [signCellEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  exact ⟨h1, h2, h3⟩)

theorem signCell_eq' {s t : SignCell D} (h1 : s.1.1 = t.1.1) (h2 : s.1.2.1 = t.1.2.1)
    (h3 : s.1.2.2.2 = t.1.2.2.2) : s = t := by
  refine signCell_eq D h1 h2 ?_
  have h : s.1.2.2.1 * s.1.2.2.2 = t.1.2.2.1 * t.1.2.2.2 := by rw [s.2, t.2, h1, h2]
  rw [h3] at h
  exact mul_right_cancel h

theorem units_eq_of_ne_of_ne {a b c : ℤˣ} (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp_all

end Cells

theorem signConflictGraphMatching : SignConflictGraphMatching := by
  intro G m n ⟨D, e, hrel⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j k hij hjk hik h1 h2 h3
    have hne : ∀ {x y : Fin G.n}, x ≠ y → e x ≠ e y := fun h h' => h (e.injective h')
    rw [hrel] at h1 h2 h3
    rcases h1 with h1 | ⟨r1, a1⟩ | ⟨c1, b1⟩
    · exact hij h1
    all_goals rcases h2 with h2 | ⟨r2, a2⟩ | ⟨c2, b2⟩
    all_goals try exact hjk h2
    all_goals rcases h3 with h3 | ⟨r3, a3⟩ | ⟨c3, b3⟩
    all_goals try exact hik h3
    · exact a3 (units_eq_of_ne_of_ne (Ne.symm a1) a2)
    · exact hne hik (signCell_eq D (r1.trans r2) c3 (units_eq_of_ne_of_ne (Ne.symm a1) a2))
    · exact hne hjk (signCell_eq D (r1.symm.trans r3) c2 (units_eq_of_ne_of_ne a1 a3))
    · exact hne hij (signCell_eq' D r1 (c3.trans c2.symm)
        (units_eq_of_ne_of_ne (Ne.symm b3) (Ne.symm b2)))
    · exact hne hij (signCell_eq D (r3.trans r2.symm) c1
        (units_eq_of_ne_of_ne (Ne.symm a3) (Ne.symm a2)))
    · exact hne hjk (signCell_eq' D r2 (c1.symm.trans c3) (units_eq_of_ne_of_ne b1 b3))
    · exact hne hik (signCell_eq' D r3 (c1.trans c2) (units_eq_of_ne_of_ne (Ne.symm b1) b2))
    · exact b3 (units_eq_of_ne_of_ne (Ne.symm b1) b2)
  · let flip : SignCell D → SignCell D := fun t =>
      ⟨(t.1.1, t.1.2.1, -t.1.2.2.1, -t.1.2.2.2), by simpa using t.2⟩
    have hflip : ∀ t, flip (flip t) = t := fun t => Subtype.ext (by simp [flip])
    refine ⟨fun i => e.symm (flip (e i)), fun i => ?_, fun i => ⟨?_, ?_⟩⟩
    · simp only [Equiv.apply_symm_apply, hflip, Equiv.symm_apply_apply]
    · intro h
      have := congrArg (fun x => (e x).1.2.2.1) h
      simp only [Equiv.apply_symm_apply, flip] at this
      exact neg_units_ne_self _ this
    · rw [hrel]
      refine Or.inr (Or.inl ⟨by simp [flip], ?_⟩)
      simp only [Equiv.apply_symm_apply, flip]
      exact units_ne_neg_self _
  · have h := Fintype.card_congr e
    rw [Fintype.card_fin, card_signCell] at h
    exact h

end B0189

end
