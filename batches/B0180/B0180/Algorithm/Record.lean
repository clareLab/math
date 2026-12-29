module

public import B0180.Algorithm.Overlap

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base j K : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n} {F : State → Prop}

def Coverage (s : Fin d → Equiv.Perm (Fin n)) (K j u : ℕ) (σ : State) :=
  SourceFlags 8 (Covered s K j u) σ ∧ History s K j u σ

def recordedCount (x : Fin n) (m : ℕ) (p : Fin n) := if p.1 < m then x.1 + 1 else x.1

def Recorded (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (m : ℕ)
    (σ : State) : Prop :=
  ∀ p : Fin n, IsFlag (σ.arrays 10 p.1) (Covered s K j (recordedCount x m p) p) ∧
    ∀ y : Fin n, Stores (σ.arrays 30 (y.1 * n + p.1)) (scl K (jOf s K y))
      (Processed s K j (recordedCount x m p) y ∧ p ∈ EC s y (scl K (jOf s K y)))

theorem Recorded.write {σ : State} {m : ℕ} (h : Recorded s K j x m σ) (v : ℤ) :
    Recorded s K j x m (σ.write 1 123 v) := by
  intro p
  refine ⟨?_, fun y => ?_⟩
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact (h p).1
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact (h p).2 y

theorem recordedCount_ne (x : Fin n) {p q : Fin n} (hne : q ≠ p) :
    recordedCount x (p.1 + 1) q = recordedCount x p.1 q := by
  have h : q.1 ≠ p.1 := fun e => hne (Fin.ext e)
  unfold recordedCount
  split_ifs <;> omega

theorem processed_same {y : Fin n} (hne : y ≠ x) :
    Processed s K j (x.1 + 1) y ↔ Processed s K j x.1 y := by
  rw [processed_succ]
  exact or_iff_left fun h => hne (Fin.ext h.2.2)

theorem Recorded.miss {p : Fin n} {σ : State} (h : Recorded s K j x p.1 σ)
    (hj : j ≤ K) (hx : x ∈ cent s K j) (hn : p ∉ EC s x (scl K j)) :
    Recorded s K j x (p.1 + 1) σ := by
  intro q
  by_cases he : q = p
  · subst q
    have old := h p
    simp only [recordedCount, lt_self_iff_false, ite_false, Nat.lt_succ_self, ite_true] at old ⊢
    refine ⟨old.1.congr ((covered_succ_of_cent hj hx).trans (or_iff_left hn)).symm,
      fun y => (old.2 y).congr ?_⟩
    by_cases hxy : y = x
    · subst y
      simp [jOf_eq hj hx, hn]
    · rw [processed_same hxy]
  · rw [recordedCount_ne x he]
    exact h q

theorem Recorded.hit {p : Fin n} {σ : State} (h : Recorded s K j x p.1 σ)
    (hj : j ≤ K) (hx : x ∈ cent s K j) (hp : p ∈ EC s x (scl K j)) :
    Recorded s K j x (p.1 + 1)
      ((σ.write 30 (x.1 * n + p.1) (scl K j)).write 10 p.1 1) := by
  intro q
  have hn : ∀ y : Fin n, y.1 * n + q.1 = x.1 * n + p.1 → y = x ∧ q = p := by
    intro y he
    have hxy : y = x := by
      rcases lt_trichotomy y.1 x.1 with hlt | hlt | hlt
      · exact absurd he (index_ne hlt q.2)
      · exact Fin.ext hlt
      · exact absurd he.symm (index_ne hlt p.2)
    subst y
    exact ⟨rfl, Fin.ext (by omega)⟩
  by_cases he : q = p
  · subst q
    have old := h p
    simp only [recordedCount, lt_self_iff_false, ite_false, Nat.lt_succ_self, ite_true] at old ⊢
    refine ⟨?_, fun y => ?_⟩
    · rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]
      exact isFlag_one.congr ⟨fun _ => (covered_succ_of_cent hj hx).2 (Or.inr hp), fun _ => trivial⟩
    · rw [State.write_arrays, ite_eq_right (by omega), State.write_arrays]
      by_cases hxy : y = x
      · subst y
        rw [ite_eq_left ⟨rfl, rfl⟩, jOf_eq hj hx]
        exact ⟨fun _ => rfl, fun hn => absurd ⟨processed_succ.2 (Or.inr ⟨hj, hx, rfl⟩), hp⟩ hn⟩
      · rw [ite_eq_right (fun hs => hxy (hn _ hs.2).1), processed_same hxy]
        exact old.2 y
  · rw [recordedCount_ne x he]
    refine ⟨?_, fun y => ?_⟩
    · rw [State.write_arrays, ite_eq_right (fun h => he (Fin.ext h.2)), State.write_arrays,
        ite_eq_right (by omega)]
      exact (h q).1
    · rw [State.write_arrays, ite_eq_right (by omega), State.write_arrays,
        ite_eq_right (fun hs => he (hn _ hs.2).2)]
      exact (h q).2 y

def recordStep : Command :=
  .cond (.get 24 (.var 123))
    (.seq (.put 28 (.var 50 * inputSize + .var 123) (.var 40)) (.put 8 (.var 123) 1)) .skip

def recordCommand := Command.loop 123 inputSize recordStep

theorem triple_record (hj : j ≤ K) (hx : x ∈ cent s K j) (hn : n * n + n < Q)
    (h123 : VarStable F 123) (h28 : ArrayStable F 28) (h8 : ArrayStable F 8)
    (hs : ∀ σ, F σ → inputSize.val Q base σ = n)
    (ht : ∀ σ, F σ → RegionTable s x (scl K j) σ)
    (hc : ∀ σ, F σ → σ.arrays 1 50 = x.1) (hr : ∀ σ, F σ → σ.arrays 1 40 = scl K j) :
    Triple Q base recordCommand (fun σ => F σ ∧ Coverage s K j x.1 σ)
      (fun σ => F σ ∧ Coverage s K j (x.1 + 1) σ) (60 + n * 300) := by
  let I := fun m σ => F σ ∧ Recorded s K j x m σ
  have step : ∀ m < n, Triple Q base recordStep
      (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 123 m) (I (m + 1)) 250 := by
    intro m hm
    rintro _ ⟨τ, ⟨hf, old⟩, rfl⟩
    let p : Fin n := ⟨m, hm⟩
    let σ := τ.write 1 123 m
    have hf' : F σ := h123 τ _ hf
    have e : σ.arrays 1 123 = m := write_var_self _ _ _
    have hl := Nat.mul_le_mul_right n x.2.le
    have pos := Term.val_add_nat
      (Term.val_mul_nat (Term.val_var_nat (hc σ hf')) (hs σ hf') (by omega))
      (Term.val_var_nat e) (by omega)
    have h1 : (Term.get 24 (.var 123)).val Q base σ ≠ 0 ↔ p ∈ EC s x (scl K j) := by
      rw [Term.val_get_nat 24 (Term.val_var_nat e) (by omega)]
      exact (ht σ hf').ne_zero_iff hx p
    rw [recordStep, Command.exec_cond, Command.cost_cond]
    by_cases hp : p ∈ EC s x (scl K j)
    · rw [ite_eq_left (h1.2 hp), ite_eq_left (h1.2 hp)]
      refine ⟨?_, by simp [Command.cost, inputSize, Expression.length]⟩
      rw [Command.exec_seq, Command.exec_put, Command.exec_put, pos,
        emod_nat (show x.1 * n + m < Q by omega), Term.val_var, hr σ hf',
        Term.val_var, State.write_arrays, ite_eq_right (by omega), e, emod_nat (by omega : m < Q)]
      exact ⟨h8 _ _ _ (h28 _ _ _ hf'), (old.write _).hit hj hx hp⟩
    · rw [ite_eq_right (mt h1.1 hp), ite_eq_right (mt h1.1 hp)]
      exact ⟨⟨hf', (old.write _).miss hj hx hp⟩, by simp [Command.cost, Expression.length]⟩
  refine (Triple.loop (I := I) (N := n) (T := 250)
    (fun σ h => by rw [hs σ h.1, Int.toNat_natCast])
    (fun σ h => ⟨h.1, fun p => ?_⟩) step).mono (fun _ h => h)
    (fun σ h => ⟨h.1, fun p => ?_, fun y p => ?_⟩) ?_
  · simp only [recordedCount, Nat.not_lt_zero, ite_false]
    exact ⟨h.2.1 p, fun y => h.2.2 y p⟩
  · simpa only [recordedCount, p.2, ite_true] using (h.2 p).1
  · simpa only [recordedCount, p.2, ite_true] using (h.2 p).2 y
  · simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat,
      Expression.length, length_systemCell]
    omega

end B0180.Ram
