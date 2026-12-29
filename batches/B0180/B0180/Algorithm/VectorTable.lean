module

public import B0180.Algorithm.BoxIndex

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base R : ℕ} {F : State → Prop}

def fillSlot (a : ℕ) (u : Term) : Command :=
  .loop 70 inputDim (.put a (.var 70) u)

theorem triple_fillSlot {a : ℕ} {u : Term} {w : Fin d → ℤ}
    (h70 : VarStable F 70) (ha : ArrayStable F a) (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (hu : ∀ σ, F σ → ∀ t : Fin d, σ.arrays 1 70 = t.1 → u.val Q base σ = w t)
    (hdQ : d < Q) :
    Triple Q base (fillSlot a u) F (fun σ => F σ ∧ Slot d a w σ)
      (50 + d * (70 + u.toExpression.length)) := by
  refine (Triple.loop (N := d) (T := 21 + u.toExpression.length) (I := fun m σ => F σ ∧
      ∀ t : Fin d, t.1 < m → σ.arrays (a + 2) t.1 = w t)
    (fun σ h => by rw [hd σ h, Int.toNat_natCast])
    (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun m hm => ?_).mono
    (fun _ h => h) (fun σ h => ⟨h.1, fun t => h.2 t t.2⟩) ?_
  · refine (Triple.put fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp only [Term.toExpression_var, Expression.length]; omega)
    obtain ⟨τ, ⟨hf, hpart⟩, rfl⟩ := hσ
    have e : (τ.write 1 70 m).arrays 1 70 = m := write_var_self _ _ _
    have hf' := h70 τ (m : ℤ) hf
    rw [Term.val_var, e, emod_nat (hm.trans hdQ)]
    refine ⟨ha _ _ _ hf', fun t ht => ?_⟩
    rw [State.write_arrays]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
    · rw [ite_eq_right (by omega), State.write_arrays, ite_eq_right (by omega)]
      exact hpart t h
    · rw [ite_eq_left ⟨rfl, h⟩]
      exact hu _ hf' t (by rw [h]; exact e)
  · simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
      length_systemCell]
    have := Nat.mul_le_mul_left d (show 47 + (21 + u.toExpression.length) ≤
      70 + u.toExpression.length by omega)
    omega

def VectorTable (a offset R : ℕ) (f : (Fin d → ℤ) → Fin d → ℤ) (σ : State) : Prop :=
  ∀ j < (2 * R + 1) ^ d, ∀ t : Fin d,
    σ.arrays (a + 2) ((offset + j) * d + t.1) = f (boxVec R j) t

def tableTerm (a : ℕ) : Term :=
  .get a ((.var 103 + .var 101) * inputDim + .var 70)

def lookupCommand (a b c : ℕ) : Command :=
  .seq (indexCommand b (.var 106)) (fillSlot c (tableTerm a))

theorem triple_lookup {a b c offset : ℕ} {w : Fin d → ℤ} {f : (Fin d → ℤ) → Fin d → ℤ}
    (h70 : VarStable F 70) (h101 : VarStable F 101) (h102 : VarStable F 102)
    (ha : ArrayStable F c) (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (ho : ∀ σ, F σ → σ.arrays 1 103 = offset) (hr : ∀ σ, F σ → σ.arrays 1 106 = R)
    (ht : ∀ σ, F σ → VectorTable a offset R f σ) (hs : ∀ σ, F σ → Slot d b w σ)
    (hw : nrm w ≤ R) (hdQ : d < Q) (hR : 2 * R + 1 ≤ Q)
    (hQ : (offset + (2 * R + 1) ^ d) * d + d < Q) (hN : (2 * R + 1) ^ d ≤ Q) :
    Triple Q base (lookupCommand a b c) F (fun σ => F σ ∧ Slot d c (f w) σ)
      (200 + d * 700) := by
  have idx := triple_index (u := .var 106) h101 h102 hd
    (fun σ h => Term.val_var_nat (hr σ h)) hs hw hdQ hR hN
  let G := fun σ => F σ ∧ ∃ j < (2 * R + 1) ^ d, boxVec R j = w ∧ σ.arrays 1 101 = j
  have g70 : VarStable G 70 := by
    rintro σ v ⟨hf, j, hj, he, hj'⟩
    exact ⟨h70 σ v hf, j, hj, he, (write_var_ne (by decide) _).trans hj'⟩
  have gc : ArrayStable G c := by
    rintro σ m v ⟨hf, j, hj, he, hj'⟩
    exact ⟨ha σ m v hf, j, hj, he, arrayStable_var 101 _ c σ m v hj'⟩
  have read : ∀ σ, G σ → ∀ t : Fin d, σ.arrays 1 70 = t.1 →
      (tableTerm a).val Q base σ = f w t := by
    rintro σ ⟨hf, j, hj, he, hj'⟩ t ht'
    have hmul := Nat.mul_le_mul_right d (Nat.add_le_add_left hj.le offset)
    have hle := Nat.le_mul_of_pos_right (offset + j) (show 0 < d by have := t.2; omega)
    have htd := t.2
    have plus := Term.val_add_nat (Q := Q) (base := base) (Term.val_var_nat (ho σ hf))
      (Term.val_var_nat hj') (by omega)
    have pos := Term.val_add_nat (Term.val_mul_nat plus (hd σ hf) (by omega))
      (Term.val_var_nat ht') (by omega)
    unfold tableTerm
    rw [Term.val_get_nat a pos (by omega), ht σ hf j hj, he]
  have get := triple_fillSlot g70 gc (fun σ h => hd σ h.1) read hdQ
  refine (idx.seq get).mono (fun _ h => h) (fun _ h => ⟨h.1.1, h.2⟩) ?_
  simp only [tableTerm, inputDim, Term.toExpression_input, Term.toExpression_ofNat,
    Term.toExpression_get, Term.toExpression_var, Term.toExpression_mul, Term.toExpression_add,
    Expression.length, length_systemCell, length_wrapExpression]
  omega

end B0180.Ram
