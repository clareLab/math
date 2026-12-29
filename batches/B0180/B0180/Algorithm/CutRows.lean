module

public import B0180.Algorithm.ImageLoop

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ}

def CutRows (a top : ℕ) (f : ℕ → Cut d) (σ : State) : Prop :=
  ∀ u < top, (∀ t : Fin d, σ.arrays (a + 2) (u * (d + 2) + t.1) = (f u).1 t) ∧
    σ.arrays (a + 2) (u * (d + 2) + d) = ((f u).2.1.1 : ℤ) ∧
    σ.arrays (a + 2) (u * (d + 2) + d + 1) = (f u).2.2

def rowTerm (k : Term) : Term := .var 150 * (inputDim + 2) + k

def appendCut (a b : ℕ) (q thr : Term) : Command :=
  .seq (.seq (.loop 70 inputDim (.put a (rowTerm (.var 70)) (.get b (.var 70))))
      (.seq (.put a (rowTerm inputDim) q) (.put a (rowTerm inputDim + 1) thr)))
    (.assign 150 (.var 150 + 1))

theorem cutRows_mono {a top top' : ℕ} {f : ℕ → Cut d} {σ : State} (h : CutRows a top f σ)
    (ht : top' ≤ top) : CutRows a top' f σ := fun u hu => h u (by omega)

theorem cutRows_write_var {a top : ℕ} {f : ℕ → Cut d} {σ : State} (h : CutRows a top f σ)
    (k : ℕ) (v : ℤ) : CutRows a top f (σ.write 1 k v) := by
  intro u hu
  obtain ⟨h1, h2, h3⟩ := h u hu
  have e : ∀ i, (σ.write 1 k v).arrays (a + 2) i = σ.arrays (a + 2) i := fun i => by
    rw [State.write_arrays, ite_eq_right (by omega)]
  exact ⟨fun t => (e _).trans (h1 t), (e _).trans h2, (e _).trans h3⟩

theorem cutRows_write_other {a b top : ℕ} {f : ℕ → Cut d} {σ : State}
    (h : CutRows a top f σ) (hab : b ≠ a) (i : ℕ) (v : ℤ) :
    CutRows a top f (σ.write (b + 2) i v) := by
  intro u hu
  obtain ⟨h1, h2, h3⟩ := h u hu
  have e : ∀ i', (σ.write (b + 2) i v).arrays (a + 2) i' = σ.arrays (a + 2) i' := fun i' => by
    rw [State.write_arrays, ite_eq_right (by omega)]
  exact ⟨fun t => (e _).trans (h1 t), (e _).trans h2, (e _).trans h3⟩

theorem cutRows_write_high {a top : ℕ} {f : ℕ → Cut d} {σ : State} (h : CutRows a top f σ)
    {i : ℕ} (hi : top * (d + 2) ≤ i) (v : ℤ) : CutRows a top f (σ.write (a + 2) i v) := by
  intro u hu
  obtain ⟨h1, h2, h3⟩ := h u hu
  have hu' : (u + 1) * (d + 2) ≤ top * (d + 2) := Nat.mul_le_mul_right _ hu
  rw [add_one_mul] at hu'
  have e : ∀ i', i' < u * (d + 2) + (d + 2) → (σ.write (a + 2) i v).arrays (a + 2) i' =
      σ.arrays (a + 2) i' := fun i' hi' => by
    rw [State.write_arrays, ite_eq_right (by omega)]
  refine ⟨fun t => (e _ ?_).trans (h1 t), (e _ (by omega)).trans h2, (e _ (by omega)).trans h3⟩
  have := t.2
  omega

theorem val_rowTerm {σ : State} {k : Term} {top kv : ℕ} (h150 : σ.arrays 1 150 = top)
    (hd : inputDim.val Q base σ = d) (hk : k.val Q base σ = kv) (hQ : top * (d + 2) + kv ≤ Q)
    (hd2 : d + 2 ≤ Q) :
    (rowTerm k).val Q base σ = ((top * (d + 2) + kv : ℕ) : ℤ) := by
  have h1 := Term.val_add_nat hd (Term.val_ofNat (Q := Q) (base := base) (σ := σ) 2)
    hd2
  have h2 := Term.val_mul_nat (Term.val_var_nat h150) h1 (show top * (d + 2) ≤ Q by omega)
  exact Term.val_add_nat h2 hk hQ

theorem triple_appendCut {F : State → Prop} {a b top : ℕ} {f : ℕ → Cut d}
    {w : Fin d → ℤ} {qv : Fin d} {c : ℤ} {q thr : Term}
    (h70 : VarStable F 70) (h150 : VarStable F 150) (ha : ArrayStable F a)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hw : ∀ σ, F σ → Slot d b w σ)
    (hq : ∀ σ, F σ → q.val Q base σ = qv.1) (hc : ∀ σ, F σ → thr.val Q base σ = c)
    (hdQ : d < Q) (hQ : (top + 1) * (d + 2) ≤ Q) :
    Triple Q base (appendCut a b q thr)
      (fun σ => (F σ ∧ σ.arrays 1 150 = top) ∧ CutRows a top f σ)
      (fun σ => (F σ ∧ σ.arrays 1 150 = ((top + 1 : ℕ) : ℤ)) ∧
        CutRows a (top + 1) (Function.update f top (w, qv, c)) σ)
      (400 + d * 200 + q.toExpression.length + thr.toExpression.length) := by
  rw [add_one_mul] at hQ
  have htop : top ≤ top * (d + 2) := Nat.le_mul_of_pos_right _ (by omega)
  let G := fun σ => (F σ ∧ σ.arrays 1 150 = top) ∧ CutRows a top f σ
  have g70 : VarStable G 70 := fun σ v h =>
    ⟨⟨h70 σ v h.1.1, (write_var_ne (by decide) _).trans h.1.2⟩, cutRows_write_var h.2 _ _⟩
  have gw : ∀ σ i v, top * (d + 2) ≤ i → G σ → G (σ.write (a + 2) i v) := fun σ i v hi h =>
    ⟨⟨ha σ i v h.1.1, arrayStable_var _ _ _ σ i v h.1.2⟩, cutRows_write_high h.2 hi v⟩
  let I := fun m σ => G σ ∧ ∀ t : Fin d, t.1 < m →
    σ.arrays (a + 2) (top * (d + 2) + t.1) = w t
  have copy : Triple Q base (.loop 70 inputDim (.put a (rowTerm (.var 70)) (.get b (.var 70))))
      G (I d) (50 + d * 200) := by
    refine (Triple.loop (N := d) (T := 150) (I := I)
      (fun σ h => by rw [hd σ h.1.1, Int.toNat_natCast])
      (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun m hm => ?_).mono
      (fun _ h => h) (fun _ h => h) ?_
    · refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
        (by rw [show (Term.get b (.var 70)).toExpression.length = 21 from rfl]; decide)
      obtain ⟨τ, ⟨hG, hpart⟩, rfl⟩ := h
      have hG' := g70 τ m hG
      have e70 : (τ.write 1 70 m).arrays 1 70 = m := write_var_self _ _ _
      have hi := val_rowTerm (Q := Q) (base := base) (k := .var 70) (kv := m) hG'.1.2
        (hd _ hG'.1.1) (Term.val_var_nat e70) (by omega) (by omega)
      rw [hi, emod_nat (by omega), val_get_slot (q := ⟨m, hm⟩) (hw _ hG'.1.1) e70 hdQ]
      refine ⟨gw _ _ _ (by omega) hG', fun t ht => ?_⟩
      rw [State.write_arrays]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | h'
      · rw [ite_eq_right (by omega), State.write_arrays, ite_eq_right (by omega)]
        exact hpart t h'
      · rw [ite_eq_left ⟨rfl, by rw [h']⟩, show t = ⟨m, hm⟩ from Fin.ext h']
    · simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      omega
  let I2 := fun σ => I d σ ∧ σ.arrays (a + 2) (top * (d + 2) + d) = qv.1
  have pq : Triple Q base (.put a (rowTerm inputDim) q) (I d) I2
      ((rowTerm inputDim).toExpression.length + q.toExpression.length + 14) := by
    refine Triple.put fun σ h => ?_
    have hi := val_rowTerm (Q := Q) (base := base) (k := inputDim) (kv := d) h.1.1.2
      (hd _ h.1.1.1) (hd _ h.1.1.1) (by omega) (by omega)
    rw [hi, emod_nat (by omega), hq σ h.1.1.1]
    refine ⟨⟨gw _ _ _ (by omega) h.1, fun t ht => ?_⟩, ?_⟩
    · rw [State.write_arrays, ite_eq_right (by have := t.2; omega)]
      exact h.2 t ht
    · rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]
  let I3 := fun σ => I2 σ ∧ σ.arrays (a + 2) (top * (d + 2) + d + 1) = c
  have pc : Triple Q base (.put a (rowTerm inputDim + 1) thr) I2 I3
      ((rowTerm inputDim + 1).toExpression.length + thr.toExpression.length + 14) := by
    refine Triple.put fun σ h => ?_
    have hi := val_rowTerm (Q := Q) (base := base) (k := inputDim) (kv := d) h.1.1.1.2
      (hd _ h.1.1.1.1) (hd _ h.1.1.1.1) (by omega) (by omega)
    have hi' := Term.val_add_nat hi (Term.val_ofNat (Q := Q) (base := base) (σ := σ) 1)
      (show top * (d + 2) + d + 1 ≤ Q by omega)
    rw [hi', emod_nat (by omega), hc σ h.1.1.1.1]
    refine ⟨⟨⟨gw _ _ _ (by omega) h.1.1, fun t ht => ?_⟩, ?_⟩, ?_⟩
    · rw [State.write_arrays, ite_eq_right (by have := t.2; omega)]
      exact h.1.2 t ht
    · rw [State.write_arrays, ite_eq_right (by omega)]
      exact h.2
    · rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]
  have inc : Triple Q base (.assign 150 (.var 150 + 1)) I3
      (fun σ => (F σ ∧ σ.arrays 1 150 = ((top + 1 : ℕ) : ℤ)) ∧
        CutRows a (top + 1) (Function.update f top (w, qv, c)) σ) 40 := by
    refine (Triple.assign fun σ h => ⟨⟨h150 σ _ h.1.1.1.1.1, ?_⟩, ?_⟩).mono (fun _ h => h)
      (fun _ h => h) (by decide)
    · rw [write_var_self, Term.val_add_nat (Term.val_var_nat h.1.1.1.1.2)
        (Term.val_ofNat (Q := Q) (base := base) (σ := σ) 1) (by omega)]
    · intro u hu
      have e : ∀ i, (σ.write 1 150 ((Term.var 150 + 1).val Q base σ)).arrays (a + 2) i =
          σ.arrays (a + 2) i := fun i => by
        rw [State.write_arrays, ite_eq_right (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h' | rfl
      · rw [Function.update_of_ne (by omega)]
        obtain ⟨h1, h2, h3⟩ := h.1.1.1.2 u h'
        exact ⟨fun t => (e _).trans (h1 t), (e _).trans h2, (e _).trans h3⟩
      · rw [Function.update_self]
        exact ⟨fun t => (e _).trans (h.1.1.2 t t.2), (e _).trans h.1.2, (e _).trans h.2⟩
  refine ((copy.seq (pq.seq pc)).seq inc).mono (fun _ h => h) (fun _ h => h) ?_
  have e1 : (rowTerm inputDim).toExpression.length = 103 := by decide
  have e2 : (rowTerm inputDim + 1).toExpression.length = 129 := by decide
  rw [e1, e2]
  omega

end B0180.Ram
