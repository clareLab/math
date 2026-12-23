module

public import B0060.Basic.Defs

@[expose] public section

namespace B0060.BI

open Statements Statements.BI

noncomputable instance (I : ConstraintSystem) : Fintype (Const I) := Fintype.ofFinite _

noncomputable instance (I : ConstraintSystem) : Fintype (Base I) := Fintype.ofFinite _

variable {I : ConstraintSystem}

theorem table_arity_le (T : Table I) : T.arity ≤ 3 := by
  cases T <;> simp [Table.arity]

theorem coord_base_lt (j : Fin 4) (hj : j ≠ 3) (o : Base I) : coord I j (.base o) = o := by
  simp [coord, hj]

theorem coord_three_base (o : Base I) : coord I 3 (.base o) = .const .zero := rfl

theorem coord_three_row (T : Table I) (t : Fin T.arity → Base I) (h : t ∈ T.tuples I) :
    coord I 3 (.row T t h) = .const (.table T) := by
  have h3 : ¬ 3 < T.arity := by
    have := table_arity_le T
    omega
  simp [coord, h3]

theorem coord_row_lt (j : Fin 4) (T : Table I) (t : Fin T.arity → Base I) (h : t ∈ T.tuples I)
    (hj : j.val < T.arity) : coord I j (.row T t h) = t ⟨j.val, hj⟩ := by
  simp [coord, hj]

theorem coord_injective :
    Function.Injective fun w : Elt I => fun j : Fin 4 => coord I j w := by
  intro w w' hw
  have h3 := congrFun hw 3
  cases w with
  | base o =>
    cases w' with
    | base o' =>
      have h0 := congrFun hw 0
      simp only [coord_base_lt 0 (by decide)] at h0
      rw [h0]
    | row T' t' h' =>
      simp only [coord_three_base, coord_three_row] at h3
      cases h3
  | row T t h =>
    cases w' with
    | base o' =>
      simp only [coord_three_base, coord_three_row] at h3
      cases h3
    | row T' t' h' =>
      simp only [coord_three_row, Base.const.injEq, Const.table.injEq] at h3
      subst h3
      have ht : t = t' := by
        funext k
        have hk : k.val < 4 := lt_of_lt_of_le k.isLt (by have := table_arity_le T; omega)
        have := congrFun hw ⟨k.val, hk⟩
        simp only [coord_row_lt ⟨k.val, hk⟩ T _ _ k.isLt] at this
        exact this
      subst ht
      rfl

theorem card_const_ge_three : 3 ≤ Nat.card (Const I) := by
  rw [Nat.card_eq_fintype_card]
  have h : Function.Injective (![Const.zero, Const.one, Const.col] : Fin 3 → Const I) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  simpa using Fintype.card_le_of_injective _ h

theorem chain_mem_iff (e : Const I ≃ Fin (Nat.card (Const I))) (w w' : Elt I) :
    ![w, w'] ∈ (B I e).rel 0 ↔ (w, w') ∈ chainRel I e := by
  simp only [B, binRel]
  exact Iff.rfl

theorem graph_mem_iff (e : Const I ≃ Fin (Nat.card (Const I))) (j : Fin 4) (w w' : Elt I) :
    ![w, w'] ∈ (B I e).rel j.succ ↔ w' = .base (coord I j w) := by
  have h : (j.succ : Fin 5).val ≠ 0 := by simp
  simp only [B, binRel, h, ↓reduceIte]
  simp only [graphRel, Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
  exact Iff.rfl

end B0060.BI
