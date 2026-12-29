module

public import B0180.Ram.Command
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {A M Q base : ℕ}

theorem divisor_ne_zero (y : ℤ) : divisor y ≠ 0 := by
  unfold divisor
  split_ifs with h <;> omega

theorem abs_divisor_le {y : ℤ} (hy : |y| ≤ Q) (hQ : 1 ≤ Q) : |divisor y| ≤ Q := by
  unfold divisor
  split_ifs with h
  · subst h
    simp only [zero_add, abs_one]
    exact_mod_cast hQ
  · simpa using hy

theorem abs_wrap_le (Q : ℕ) (v : ℤ) : |wrap Q v| ≤ Q := by
  unfold wrap
  have h1 : (0 : ℤ) < 2 * Q + 1 := by omega
  have h2 := Int.emod_nonneg (v + Q) h1.ne'
  have h3 := Int.emod_lt_of_pos (v + Q) h1
  rw [abs_le]
  constructor <;> omega

theorem wrap_of_abs_le {v : ℤ} (h : |v| ≤ Q) : wrap Q v = v := by
  unfold wrap
  rw [abs_le] at h
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  ring

theorem abs_ediv_le (x y : ℤ) : |x / y| ≤ |x| := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast Int.natAbs_ediv_le_natAbs x y

theorem abs_emod_le {x y : ℤ} (hy : y ≠ 0) : |x % y| ≤ |y| := by
  have h1 := Int.emod_nonneg x hy
  have h2 := Int.emod_lt x hy
  rw [abs_of_nonneg h1, Int.abs_eq_natAbs]
  omega

theorem abs_ite_le (p : Prop) [Decidable p] (hQ : 1 ≤ Q) :
    |(if p then (1 : ℤ) else 0)| ≤ Q := by
  split_ifs <;> simp only [abs_one, abs_zero] <;> omega

theorem abs_operate_le {o : Operation} {x y : ℤ} (hx : |x| ≤ Q) (hy : |y| ≤ Q) (hQ : 1 ≤ Q) :
    |operate Q o x y| ≤ Q := by
  cases o with
  | add => exact abs_wrap_le Q _
  | sub => exact abs_wrap_le Q _
  | mul => exact abs_wrap_le Q _
  | div => exact (abs_ediv_le x _).trans hx
  | mod => exact (abs_emod_le (divisor_ne_zero y)).trans (abs_divisor_le hy hQ)
  | lt => exact abs_ite_le _ hQ
  | eq => exact abs_ite_le _ hQ

theorem emod_index_lt {v : ℤ} {m : ℕ} (hm : 1 ≤ m) : (v % m).toNat < m := by
  have h1 : (m : ℤ) ≠ 0 := by omega
  have h2 := Int.emod_nonneg v h1
  have h3 := Int.emod_lt_of_pos v (show (0 : ℤ) < m by omega)
  omega

theorem Term.abs_val_le (hQ : 1024 ≤ Q) (hb : 1 ≤ base) (hA : 3 ≤ A) {σ : State}
    (hσ : Bounded A Q base σ) (e : Term) (he : e.wf A = true) : |e.val Q base σ| ≤ Q := by
  induction e with
  | lit v =>
    simp only [Term.wf, decide_eq_true_eq] at he
    simp only [Term.val]
    rw [Int.abs_eq_natAbs]
    omega
  | var k => exact hσ.arrays 1 le_rfl (by omega) k
  | get j e _ =>
    simp only [Term.wf, Bool.and_eq_true, decide_eq_true_eq] at he
    exact hσ.arrays (j + 2) (by omega) he.1 _
  | input e _ => exact hσ.memory _ (emod_index_lt hb)
  | bin o a b iha ihb =>
    simp only [Term.wf, Bool.and_eq_true] at he
    exact abs_operate_le (iha he.1) (ihb he.2) (by omega)

theorem safe_systemCell {σ : State} {i : ℕ} (hA : 0 < A) (hi : i ≤ M)
    (hv : |σ.arrays 0 i| ≤ M) : (systemCell i).Safe A M base σ := by
  have h0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i
  have hi' : (i : ℤ) ≤ M := by exact_mod_cast hi
  simp only [systemCell, Expression.Safe, Expression.value, Int.toNat_natCast, abs_of_nonneg h0]
  exact ⟨hi', hA, h0, hi', hv⟩

@[simp] theorem value_systemCell (σ : State) (i : ℕ) :
    (systemCell i).value σ = σ.arrays 0 i := by
  simp [systemCell, Expression.value]

theorem safe_op {o : Operation} {x y : Expression} {σ : State} {v : ℤ}
    (hx : x.Safe A M base σ) (hy : y.Safe A M base σ)
    (he : o.eval (x.value σ) (y.value σ) = some v) (hv : |v| ≤ M) :
    (Expression.op o x y).Safe A M base σ ∧ (Expression.op o x y).value σ = v := by
  have hval : (Expression.op o x y).value σ = v := by
    simp [Expression.value, he]
  refine ⟨⟨hx, hy, by rw [he]; rfl, by rw [hval]; exact hv⟩, hval⟩

section Compilation

variable (hp : Params A M Q base) {σ : State} (hσ : Bounded A Q base σ)
include hp hσ

omit hσ in
theorem params_facts : (Q : ℤ) ≤ M ∧ 2 * (Q : ℤ) + 1 ≤ M ∧ 3 * (Q : ℤ) ≤ M ∧
    (Q : ℤ) * Q + 2 * Q ≤ M ∧ (1024 : ℤ) ≤ Q := by
  have h := hp.m
  have hq := hp.q
  have h' : ((Q : ℤ) + 2) ^ 2 ≤ M := by exact_mod_cast h
  have hq' : (1024 : ℤ) ≤ Q := by exact_mod_cast hq
  refine ⟨?_, ?_, ?_, ?_, hq'⟩ <;> nlinarith

theorem safe_cell_q : (systemCell 0).Safe A M base σ ∧ (systemCell 0).value σ = Q := by
  obtain ⟨h1, -, -, -, -⟩ := params_facts hp
  refine ⟨safe_systemCell (by have := hp.a; omega) (by omega) ?_, by simp [hσ.q]⟩
  rw [hσ.q, abs_of_nonneg (Int.natCast_nonneg Q)]
  exact h1

theorem safe_cell_w : (systemCell 1).Safe A M base σ ∧ (systemCell 1).value σ = 2 * Q + 1 := by
  obtain ⟨-, h2, -, -, -⟩ := params_facts hp
  have hM : 1 ≤ M := by have := hp.m; have := hp.q; nlinarith
  refine ⟨safe_systemCell (by have := hp.a; omega) hM ?_, by simp [hσ.w]⟩
  rw [hσ.w, abs_of_nonneg (by positivity)]
  exact h2

theorem safe_cell_b : (systemCell 2).Safe A M base σ ∧ (systemCell 2).value σ = base := by
  obtain ⟨h1, -, -, -, -⟩ := params_facts hp
  have hM : 2 ≤ M := by have := hp.m; have := hp.q; nlinarith
  refine ⟨safe_systemCell (by have := hp.a; omega) hM ?_, by simp [hσ.b]⟩
  rw [hσ.b, abs_of_nonneg (Int.natCast_nonneg base)]
  have := hp.bq
  have : (base : ℤ) ≤ Q := by exact_mod_cast this
  omega

theorem safe_wrapExpression {x : Expression} (hx : x.Safe A M base σ)
    (hxv : |x.value σ| ≤ (Q : ℤ) * Q + Q) :
    (wrapExpression x).Safe A M base σ ∧ (wrapExpression x).value σ = wrap Q (x.value σ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := params_facts hp
  obtain ⟨sq, vq⟩ := safe_cell_q hp hσ
  obtain ⟨sw, vw⟩ := safe_cell_w hp hσ
  have hw : (0 : ℤ) < 2 * Q + 1 := by omega
  obtain ⟨s1, v1⟩ := safe_op (o := .add) hx sq (v := x.value σ + Q) (by rw [vq]; rfl)
    (by rw [abs_le] at hxv ⊢; constructor <;> nlinarith)
  obtain ⟨s2, v2⟩ := safe_op (o := .mod) s1 sw (v := (x.value σ + Q) % (2 * Q + 1))
    (by rw [v1, vw]; simp [Operation.eval, hw.ne'])
    (by
      have := Int.emod_nonneg (x.value σ + Q) hw.ne'
      have := Int.emod_lt_of_pos (x.value σ + Q) hw
      rw [abs_le]; constructor <;> omega)
  obtain ⟨s3, v3⟩ := safe_op (o := .sub) s2 sq (v := wrap Q (x.value σ)) (by rw [v2, vq]; rfl)
    ((abs_wrap_le Q _).trans h1)
  exact ⟨s3, v3⟩

omit hσ in
theorem safe_divisorExpression {y : Expression} (hy : y.Safe A M base σ)
    (hyv : |y.value σ| ≤ Q) :
    (divisorExpression y).Safe A M base σ ∧
      (divisorExpression y).value σ = divisor (y.value σ) := by
  obtain ⟨h1, -, -, -, h5⟩ := params_facts hp
  have hc : (Expression.const 0).Safe A M base σ := by
    simp only [Expression.Safe, abs_zero]
    omega
  obtain ⟨s1, v1⟩ := safe_op (o := .eq) hy hc (v := if y.value σ = 0 then 1 else 0) rfl
    ((abs_ite_le _ (by omega)).trans h1)
  obtain ⟨s2, v2⟩ := safe_op (o := .add) hy s1 (v := divisor (y.value σ))
    (by rw [v1]; rfl) ((abs_divisor_le hyv (by omega)).trans (by
      have : (Q : ℤ) ≤ M := h1
      exact_mod_cast this))
  exact ⟨s2, v2⟩

theorem Term.correct (e : Term) (he : e.wf A = true) :
    e.toExpression.Safe A M base σ ∧ e.toExpression.value σ = e.val Q base σ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := params_facts hp
  have hA := hp.a
  induction e with
  | lit v =>
    simp only [Term.wf, decide_eq_true_eq] at he
    refine ⟨?_, rfl⟩
    show |v| ≤ M
    rw [Int.abs_eq_natAbs]
    omega
  | var k =>
    simp only [Term.wf, decide_eq_true_eq] at he
    have h0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    have hk : (k : ℤ) ≤ M := by omega
    refine ⟨?_, by simp [Term.toExpression, Term.val, Expression.value]⟩
    simp only [Term.toExpression, Expression.Safe, Expression.value, Int.toNat_natCast,
      abs_of_nonneg h0]
    exact ⟨hk, by omega, h0, hk, (hσ.arrays 1 le_rfl (by omega) k).trans h1⟩
  | get j e ih =>
    simp only [Term.wf, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨se, ve⟩ := ih he.2
    obtain ⟨sq, vq⟩ := safe_cell_q hp hσ
    have hQ0 : (0 : ℤ) < Q := by omega
    have hm0 := Int.emod_nonneg (e.val Q base σ) hQ0.ne'
    have hm1 := Int.emod_lt_of_pos (e.val Q base σ) hQ0
    obtain ⟨s1, v1⟩ := safe_op (o := .mod) se sq (v := e.val Q base σ % Q)
      (by rw [ve, vq]; simp [Operation.eval]; omega)
      (by rw [abs_of_nonneg hm0]; omega)
    refine ⟨⟨s1, by omega, by rw [v1]; exact hm0, by rw [v1]; omega, ?_⟩, ?_⟩
    · rw [v1]
      exact (hσ.arrays (j + 2) (by omega) he.1 _).trans h1
    · show σ.arrays (j + 2) ((Expression.op .mod e.toExpression (systemCell 0)).value σ).toNat =
        _
      rw [v1]
      rfl
  | input e ih =>
    simp only [Term.wf] at he
    obtain ⟨se, ve⟩ := ih he
    obtain ⟨sb, vb⟩ := safe_cell_b hp hσ
    have hb0 : (0 : ℤ) < base := by have := hp.b; omega
    have hbq : (base : ℤ) ≤ Q := by exact_mod_cast hp.bq
    have hm0 := Int.emod_nonneg (e.val Q base σ) hb0.ne'
    have hm1 := Int.emod_lt_of_pos (e.val Q base σ) hb0
    obtain ⟨s1, v1⟩ := safe_op (o := .mod) se sb (v := e.val Q base σ % base)
      (by rw [ve, vb]; simp [Operation.eval]; omega)
      (by rw [abs_of_nonneg hm0]; omega)
    refine ⟨⟨s1, by rw [v1]; exact hm0, by rw [v1]; exact hm1, ?_⟩, ?_⟩
    · rw [v1]
      exact (hσ.memory _ (emod_index_lt hp.b)).trans h1
    · show σ.memory ((Expression.op .mod e.toExpression (systemCell 2)).value σ).toNat = _
      rw [v1]
      rfl
  | bin o a b iha ihb =>
    simp only [Term.wf, Bool.and_eq_true] at he
    obtain ⟨sa, va⟩ := iha he.1
    obtain ⟨sb, vb⟩ := ihb he.2
    have ba := Term.abs_val_le hp.q hp.b hA hσ a he.1
    have bb := Term.abs_val_le hp.q hp.b hA hσ b he.2
    rw [abs_le] at ba bb
    cases o with
    | add =>
      obtain ⟨s1, v1⟩ := safe_op (o := .add) sa sb (v := a.val Q base σ + b.val Q base σ)
        (by rw [va, vb]; rfl) (by rw [abs_le]; constructor <;> omega)
      obtain ⟨s2, v2⟩ := safe_wrapExpression hp hσ s1
        (by rw [v1, abs_le]; constructor <;> nlinarith)
      exact ⟨s2, v2.trans (congrArg (wrap Q) v1)⟩
    | sub =>
      obtain ⟨s1, v1⟩ := safe_op (o := .sub) sa sb (v := a.val Q base σ - b.val Q base σ)
        (by rw [va, vb]; rfl) (by rw [abs_le]; constructor <;> omega)
      obtain ⟨s2, v2⟩ := safe_wrapExpression hp hσ s1
        (by rw [v1, abs_le]; constructor <;> nlinarith)
      exact ⟨s2, v2.trans (congrArg (wrap Q) v1)⟩
    | mul =>
      have hm : |a.val Q base σ * b.val Q base σ| ≤ (Q : ℤ) * Q := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ba) (abs_le.2 bb) (abs_nonneg _) (by positivity)
      obtain ⟨s1, v1⟩ := safe_op (o := .mul) sa sb (v := a.val Q base σ * b.val Q base σ)
        (by rw [va, vb]; rfl) (by linarith)
      obtain ⟨s2, v2⟩ := safe_wrapExpression hp hσ s1 (by rw [v1]; linarith)
      exact ⟨s2, v2.trans (congrArg (wrap Q) v1)⟩
    | div =>
      obtain ⟨sd, vd⟩ := safe_divisorExpression hp sb (by rw [vb, abs_le]; exact bb)
      obtain ⟨s1, v1⟩ := safe_op (o := .div) sa sd
        (v := a.val Q base σ / divisor (b.val Q base σ))
        (by rw [va, vd, vb]; simp [Operation.eval, divisor_ne_zero])
        ((abs_ediv_le _ _).trans (by rw [abs_le]; constructor <;> omega))
      exact ⟨s1, v1⟩
    | mod =>
      obtain ⟨sd, vd⟩ := safe_divisorExpression hp sb (by rw [vb, abs_le]; exact bb)
      obtain ⟨s1, v1⟩ := safe_op (o := .mod) sa sd
        (v := a.val Q base σ % divisor (b.val Q base σ))
        (by rw [va, vd, vb]; simp [Operation.eval, divisor_ne_zero])
        ((abs_emod_le (divisor_ne_zero _)).trans
          ((abs_divisor_le (abs_le.2 bb) (by omega)).trans h1))
      exact ⟨s1, v1⟩
    | lt =>
      obtain ⟨s1, v1⟩ := safe_op (o := .lt) sa sb
        (v := if a.val Q base σ < b.val Q base σ then 1 else 0)
        (by rw [va, vb]; rfl) ((abs_ite_le _ (by omega)).trans h1)
      exact ⟨s1, v1⟩
    | eq =>
      obtain ⟨s1, v1⟩ := safe_op (o := .eq) sa sb
        (v := if a.val Q base σ = b.val Q base σ then 1 else 0)
        (by rw [va, vb]; rfl) ((abs_ite_le _ (by omega)).trans h1)
      exact ⟨s1, v1⟩

theorem Term.eval_eq (e : Term) (he : e.wf A = true) :
    e.toExpression.eval A M base σ = some (e.val Q base σ) := by
  obtain ⟨s, v⟩ := Term.correct hp hσ e he
  rw [Expression.eval_of_safe _ s, v]

end Compilation

end B0180.Ram
