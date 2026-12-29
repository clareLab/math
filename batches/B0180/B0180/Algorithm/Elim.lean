module

public import B0180.Algorithm.Slot
public import B0180.Lattice.IntegerElim
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d Q base : ℕ} [NeZero d]

def YTable (v : ℕ → Fin d → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∀ m < i, ∀ t : Fin d, σ.arrays 15 (m * d + t.1) = elimNum v m (v m) t

def PivotTable (v : ℕ → Fin d → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∀ m < i, σ.arrays 16 m = ((maxIndex (elimNum v m (v m)) : Fin d) : ℕ)

def elimRow (a : ℕ) : Command :=
  .put a (.var 85)
    (.var 83 * .get a (.var 85) - .var 84 * .get 13 (.var 81 * inputDim + .var 85))

def elimLevel (a : ℕ) : Command :=
  .seq (.assign 82 (.get 14 (.var 81)))
    (.seq (.assign 83 (.get 13 (.var 81 * inputDim + .var 82)))
      (.seq (.assign 84 (.get a (.var 82))) (.loop 85 inputDim (elimRow a))))

def elimCommand (a : ℕ) : Command := .loop 81 (.var 80) (elimLevel a)

theorem abs_mul_le_sq {x y : ℤ} {B : ℕ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x * y| ≤ ((B * B : ℕ) : ℤ) := by
  rw [abs_mul]
  push_cast
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

theorem abs_sub_le_two {x y : ℤ} {X : ℤ} (hx : |x| ≤ X) (hy : |y| ≤ X) : |x - y| ≤ 2 * X := by
  have h1 := abs_le.1 hx
  have h2 := abs_le.1 hy
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem elimNum_succ_apply (v : ℕ → Fin d → ℤ) (m : ℕ) (z : Fin d → ℤ) (t : Fin d) :
    elimNum v (m + 1) z t = elimNum v m (v m) (maxIndex (elimNum v m (v m))) * elimNum v m z t -
      elimNum v m z (maxIndex (elimNum v m (v m))) * elimNum v m (v m) t := rfl

def RowState (F : State → Prop) (a : ℕ) (v : ℕ → Fin d → ℤ) (z : Fin d → ℤ) (m t : ℕ)
    (σ : State) : Prop :=
  F σ ∧ σ.arrays 1 81 = m ∧
    σ.arrays 1 82 = ((maxIndex (elimNum v m (v m)) : Fin d) : ℕ) ∧
    σ.arrays 1 83 = elimNum v m (v m) (maxIndex (elimNum v m (v m))) ∧
    σ.arrays 1 84 = elimNum v m z (maxIndex (elimNum v m (v m))) ∧
    ∀ t' : Fin d, σ.arrays (a + 2) t'.1 =
      if t'.1 < t then elimNum v (m + 1) z t' else elimNum v m z t'

theorem RowState.write_var {F : State → Prop} {a : ℕ} {v : ℕ → Fin d → ℤ} {z : Fin d → ℤ}
    {m t : ℕ} {σ : State} (h : RowState F a v z m t σ) (hF : VarStable F 85) (x : ℤ) :
    RowState F a v z m t (σ.write 1 85 x) :=
  ⟨hF _ _ h.1, (write_var_ne (by decide) _).trans h.2.1,
    (write_var_ne (by decide) _).trans h.2.2.1, (write_var_ne (by decide) _).trans h.2.2.2.1,
    (write_var_ne (by decide) _).trans h.2.2.2.2.1, fun t' => by
      rw [State.write_arrays, ite_eq_right (by omega)]
      exact h.2.2.2.2.2 t'⟩

theorem triple_elimRow {F : State → Prop} {a : ℕ} {v : ℕ → Fin d → ℤ} {z : Fin d → ℤ}
    {i m t B : ℕ} (h85 : VarStable F 85) (ha : ArrayStable F a)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hY : ∀ σ, F σ → YTable v i σ)
    (hm : m < i) (ht : t < d) (hid : i ≤ d) (hdQ : d * d + d < Q)
    (hB : ∀ t : Fin d, |elimNum v m (v m) t| ≤ B ∧ |elimNum v m z t| ≤ B)
    (hBQ : 2 * (B * B) ≤ Q) :
    Triple Q base (elimRow a) (fun σ => ∃ τ, RowState F a v z m t τ ∧ σ = τ.write 1 85 t)
      (RowState F a v z m (t + 1)) 219 := by
  refine (Triple.put fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h) (by
    simp only [inputDim, Term.toExpression_sub, Term.toExpression_mul,
      Term.toExpression_add, Term.toExpression_var, Term.toExpression_get,
      Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
      length_wrapExpression, length_systemCell]
    omega)
  obtain ⟨τ, hR, rfl⟩ := hσ
  have hR' := hR.write_var h85 (t : ℤ)
  obtain ⟨hF, h81, h82, h83, h84, hsl⟩ := hR'
  have e85 : (τ.write 1 85 t).arrays 1 85 = t := write_var_self _ _ _
  set σ := τ.write 1 85 t with hσdef
  set Y := elimNum v m (v m) with hYdef
  set p := maxIndex Y with hpdef
  have hmd : m * d + t < Q := by
    have : m * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hidx : (Term.var 81 * inputDim + Term.var 85).val Q base σ = ((m * d + t : ℕ) : ℤ) :=
    Term.val_add_nat (Term.val_mul_nat (Term.val_var_nat h81) (hd σ hF) (by
      have : m * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
      omega)) (Term.val_var_nat e85) hmd.le
  have hgY : (Term.get 13 (Term.var 81 * inputDim + Term.var 85)).val Q base σ = Y ⟨t, ht⟩ := by
    rw [Term.val_get_nat 13 hidx hmd]
    exact hY σ hF m hm ⟨t, ht⟩
  have hga : (Term.get a (Term.var 85)).val Q base σ = elimNum v m z ⟨t, ht⟩ := by
    rw [Term.val_get_nat a (Term.val_var_nat e85) (by omega)]
    have := hsl ⟨t, ht⟩
    rw [ite_eq_right (lt_irrefl t)] at this
    exact this
  have hBB : ((B * B : ℕ) : ℤ) ≤ Q := by exact_mod_cast (show B * B ≤ Q by omega)
  have hBB2 : 2 * ((B * B : ℕ) : ℤ) ≤ Q := by exact_mod_cast hBQ
  have hp1 : |Y p * elimNum v m z ⟨t, ht⟩| ≤ ((B * B : ℕ) : ℤ) :=
    abs_mul_le_sq (hB p).1 (hB ⟨t, ht⟩).2
  have hp2 : |elimNum v m z p * Y ⟨t, ht⟩| ≤ ((B * B : ℕ) : ℤ) :=
    abs_mul_le_sq (hB p).2 (hB ⟨t, ht⟩).1
  have hv : (Term.var 83 * Term.get a (Term.var 85) -
      Term.var 84 * Term.get 13 (Term.var 81 * inputDim + Term.var 85)).val Q base σ =
      elimNum v (m + 1) z ⟨t, ht⟩ := by
    rw [elimNum_succ_apply]
    exact val_sub_int (val_mul_int (val_var_int h83) hga (hp1.trans hBB))
      (val_mul_int (val_var_int h84) hgY (hp2.trans hBB)) ((abs_sub_le_two hp1 hp2).trans hBB2)
  rw [hv, Term.val_var, e85, emod_nat (show t < Q by omega)]
  refine ⟨ha _ _ _ hF, ?_, ?_, ?_, ?_, fun t' => ?_⟩
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h81
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h82
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h83
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h84
  · rw [State.write_arrays]
    by_cases htt : t'.1 = t
    · rw [ite_eq_left ⟨rfl, htt⟩, ite_eq_left (by omega)]
      have e : t' = ⟨t, ht⟩ := Fin.ext htt
      rw [e]
    · rw [ite_eq_right (fun h => htt h.2), hsl t']
      by_cases hlt : t'.1 < t
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

theorem triple_elimLevel {F : State → Prop} {a : ℕ} {v : ℕ → Fin d → ℤ} {z : Fin d → ℤ}
    {i m B : ℕ} (h81 : VarStable F 81) (h82 : VarStable F 82) (h83 : VarStable F 83)
    (h84 : VarStable F 84) (h85 : VarStable F 85) (ha : ArrayStable F a)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hY : ∀ σ, F σ → YTable v i σ)
    (hp : ∀ σ, F σ → PivotTable v i σ) (hm : m < i) (hid : i ≤ d) (hdQ : d * d + d < Q)
    (hB : ∀ t : Fin d, |elimNum v m (v m) t| ≤ B ∧ |elimNum v m z t| ≤ B)
    (hBQ : 2 * (B * B) ≤ Q) :
    Triple Q base (elimLevel a)
      (fun σ => ∃ τ, (F τ ∧ Slot d a (elimNum v m z) τ) ∧ σ = τ.write 1 81 m)
      (fun σ => F σ ∧ Slot d a (elimNum v (m + 1) z) σ) (200 + d * 300) := by
  set Y := elimNum v m (v m) with hYdef
  set p := maxIndex Y with hpdef
  have hmd : ∀ t < d, m * d + t < Q := fun t ht => by
    have : m * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
    omega
  have s1 : Triple Q base (.assign 82 (.get 14 (.var 81)))
      (fun σ => ∃ τ, (F τ ∧ Slot d a (elimNum v m z) τ) ∧ σ = τ.write 1 81 m)
      (fun σ => (F σ ∧ Slot d a (elimNum v m z) σ) ∧ σ.arrays 1 81 = m ∧
        σ.arrays 1 82 = (p : ℕ)) 30 := by
    refine (Triple.assign fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨τ, ⟨hF, hsl⟩, rfl⟩ := hσ
    have hF' := h81 τ (m : ℤ) hF
    have e81 : (τ.write 1 81 m).arrays 1 81 = m := write_var_self _ _ _
    have hpv : (τ.write 1 81 m).arrays 16 m = (p : ℕ) := hp _ hF' m hm
    rw [Term.val_get_nat 14 (Term.val_var_nat e81) (by omega), hpv]
    exact ⟨⟨h82 _ _ hF', varStable_slot a _ 82 _ _ (varStable_slot a _ 81 _ _ hsl)⟩,
      (write_var_ne (by decide) _).trans e81, write_var_self _ _ _⟩
  have s2 : Triple Q base (.assign 83 (.get 13 (.var 81 * inputDim + .var 82)))
      (fun σ => (F σ ∧ Slot d a (elimNum v m z) σ) ∧ σ.arrays 1 81 = m ∧
        σ.arrays 1 82 = (p : ℕ))
      (fun σ => (F σ ∧ Slot d a (elimNum v m z) σ) ∧ σ.arrays 1 81 = m ∧
        σ.arrays 1 82 = (p : ℕ) ∧ σ.arrays 1 83 = Y p) 100 := by
    refine (Triple.assign fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h) (by
      simp only [inputDim, Term.toExpression_add, Term.toExpression_mul, Term.toExpression_var,
        Term.toExpression_get, Term.toExpression_input, Term.toExpression_ofNat,
        Expression.length, length_wrapExpression, length_systemCell]
      omega)
    obtain ⟨⟨hF, hsl⟩, e81, e82⟩ := hσ
    have hidx : (Term.var 81 * inputDim + Term.var 82).val Q base σ = ((m * d + p : ℕ) : ℤ) :=
      Term.val_add_nat (Term.val_mul_nat (Term.val_var_nat e81) (hd σ hF) (by
        have := hmd 0 (NeZero.pos d)
        omega)) (Term.val_var_nat e82) (hmd p p.2).le
    rw [Term.val_get_nat 13 hidx (hmd p p.2)]
    have hy : σ.arrays 15 (m * d + p) = Y p := hY σ hF m hm p
    rw [hy]
    exact ⟨⟨h83 _ _ hF, varStable_slot a _ 83 _ _ hsl⟩, (write_var_ne (by decide) _).trans e81,
      (write_var_ne (by decide) _).trans e82, write_var_self _ _ _⟩
  have s3 : Triple Q base (.assign 84 (.get a (.var 82)))
      (fun σ => (F σ ∧ Slot d a (elimNum v m z) σ) ∧ σ.arrays 1 81 = m ∧
        σ.arrays 1 82 = (p : ℕ) ∧ σ.arrays 1 83 = Y p)
      (RowState F a v z m 0) 30 := by
    refine (Triple.assign fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨⟨hF, hsl⟩, e81, e82, e83⟩ := hσ
    have hz : σ.arrays (a + 2) p = elimNum v m z p := hsl p
    rw [Term.val_get_nat a (Term.val_var_nat e82) (by have := p.2; omega), hz]
    refine ⟨h84 _ _ hF, (write_var_ne (by decide) _).trans e81,
      (write_var_ne (by decide) _).trans e82, (write_var_ne (by decide) _).trans e83,
      write_var_self _ _ _, fun t' => ?_⟩
    rw [ite_eq_right (Nat.not_lt_zero _)]
    exact varStable_slot a _ 84 _ _ hsl t'
  have s4 := Triple.loop (Q := Q) (base := base) (k := 85) (e := inputDim) (N := d)
    (b := elimRow a) (T := 219) (P := RowState F a v z m 0) (I := RowState F a v z m)
    (fun σ h => by rw [hd σ h.1, Int.toNat_natCast]) (fun σ h => h)
    fun t ht => triple_elimRow h85 ha hd hY hm ht hid hdQ hB hBQ
  refine (s1.seq (s2.seq (s3.seq s4))).mono (fun _ h => h)
    (fun σ h => ⟨h.1, fun t' => by rw [h.2.2.2.2.2 t', ite_eq_left t'.2]⟩) ?_
  simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  omega

theorem triple_elim {F : State → Prop} {a : ℕ} {v : ℕ → Fin d → ℤ} {z : Fin d → ℤ}
    {i B : ℕ} (h81 : VarStable F 81) (h82 : VarStable F 82) (h83 : VarStable F 83)
    (h84 : VarStable F 84) (h85 : VarStable F 85) (ha : ArrayStable F a)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hi : ∀ σ, F σ → σ.arrays 1 80 = i)
    (hY : ∀ σ, F σ → YTable v i σ) (hp : ∀ σ, F σ → PivotTable v i σ) (hid : i ≤ d)
    (hdQ : d * d + d < Q)
    (hB : ∀ m < i, ∀ t : Fin d, |elimNum v m (v m) t| ≤ B ∧ |elimNum v m z t| ≤ B)
    (hBQ : 2 * (B * B) ≤ Q) :
    Triple Q base (elimCommand a) (fun σ => F σ ∧ Slot d a z σ)
      (fun σ => F σ ∧ Slot d a (elimNum v i z) σ) (50 + i * (250 + d * 300)) :=
  (Triple.loop (N := i) (T := 200 + d * 300)
    (I := fun m σ => F σ ∧ Slot d a (elimNum v m z) σ)
    (fun σ h => by rw [Term.val_var, hi σ h.1, Int.toNat_natCast]) (fun σ h => h)
    fun m hm => triple_elimLevel h81 h82 h83 h84 h85 ha hd hY hp hm hid hdQ
      (hB m hm) hBQ).mono (fun _ h => h) (fun _ h => h) (by
    simp only [Term.toExpression_var, Expression.length]
    nlinarith)

end B0180.Ram
