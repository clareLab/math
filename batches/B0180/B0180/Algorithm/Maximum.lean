module

public import B0180.Algorithm.Scan
public import B0180.Lattice.IntegerElim

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d Q base : ℕ}

theorem Command.exec_frameRule {F : State → Prop} (p : Command)
    (hv : ∀ k, p.writesVar k = true → VarStable F k)
    (ha : ∀ j, p.writesArray j = true → ArrayStable F j) (ho : p.writesOutput = false) :
    ∀ σ, F σ → F (p.exec Q base σ) := by
  induction p with
  | skip => intro σ h; exact h
  | assign k e => intro σ h; exact hv k (by simp [Command.writesVar]) σ _ h
  | put j i e => intro σ h; exact ha j (by simp [Command.writesArray]) σ _ _ h
  | output i e => simp [Command.writesOutput] at ho
  | seq a b iha ihb =>
    intro σ h
    simp only [Command.writesOutput, Bool.or_eq_false_iff] at ho
    have h1 := iha (fun k hk => hv k (by simp [Command.writesVar, hk]))
      (fun j hj => ha j (by simp [Command.writesArray, hj])) ho.1 σ h
    exact ihb (fun k hk => hv k (by simp [Command.writesVar, hk]))
      (fun j hj => ha j (by simp [Command.writesArray, hj])) ho.2 _ h1
  | cond e a b iha ihb =>
    intro σ h
    simp only [Command.writesOutput, Bool.or_eq_false_iff] at ho
    rw [Command.exec_cond]
    split_ifs
    · exact iha (fun k hk => hv k (by simp [Command.writesVar, hk]))
        (fun j hj => ha j (by simp [Command.writesArray, hj])) ho.1 σ h
    · exact ihb (fun k hk => hv k (by simp [Command.writesVar, hk]))
        (fun j hj => ha j (by simp [Command.writesArray, hj])) ho.2 σ h
  | loop k e b ih =>
    intro σ h
    simp only [Command.writesOutput] at ho
    rw [Command.exec_loop]
    exact loopRun_frame (ih (fun k' hk => hv k' (by simp [Command.writesVar, hk]))
      (fun j hj => ha j (by simp [Command.writesArray, hj])) ho)
      (fun τ j hτ => hv k (by simp [Command.writesVar]) τ _ hτ) _ _ _ h

theorem Triple.frameRule {p : Command} {P R F : State → Prop} {T : ℕ}
    (h : Triple Q base p P R T) (hv : ∀ k, p.writesVar k = true → VarStable F k)
    (ha : ∀ j, p.writesArray j = true → ArrayStable F j) (ho : p.writesOutput = false) :
    Triple Q base p (fun σ => P σ ∧ F σ) (fun σ => R σ ∧ F σ) T :=
  h.frame (Command.exec_frameRule p hv ha ho)

def maxStep (a : ℕ) : Command :=
  .seq (.assign 78 (.get a (.var 70)))
    (.seq (.cond (.lt (.var 78) 0) (.assign 78 (0 - .var 78)) .skip)
      (.cond (.lt (.var 76) (.var 78)) (.seq (.assign 76 (.var 78)) (.assign 77 (.var 70))) .skip))

def maxCommand (a : ℕ) : Command :=
  .seq (.seq (.assign 76 (0 - 1)) (.assign 77 0)) (.loop 70 inputDim (maxStep a))

def MaxState [NeZero d] (F : State → Prop) (y : Fin d → ℤ) (t : ℕ) (σ : State) : Prop :=
  F σ ∧ ∃ p : Fin d, σ.arrays 1 77 = p.1 ∧ (t = 0 → σ.arrays 1 76 = -1) ∧
    (0 < t → σ.arrays 1 76 = (y p).natAbs ∧ p.1 < t ∧
      (∀ k : Fin d, k.1 < t → (y k).natAbs ≤ (y p).natAbs) ∧
      ∀ k : Fin d, k < p → (y k).natAbs < (y p).natAbs)

theorem maxIndex_eq_of [NeZero d] {y : Fin d → ℤ} {p : Fin d}
    (h1 : ∀ k, (y k).natAbs ≤ (y p).natAbs) (h2 : ∀ k, k < p → (y k).natAbs < (y p).natAbs) :
    maxIndex y = p := by
  unfold maxIndex
  have hp : p ∈ univ.filter fun k => ∀ k', (y k').natAbs ≤ (y k).natAbs :=
    mem_filter.2 ⟨mem_univ p, h1⟩
  refine le_antisymm (min'_le _ _ hp) (le_min' _ _ _ fun k hk => ?_)
  have hk := (mem_filter.1 hk).2 p
  by_contra hlt
  push Not at hlt
  exact absurd hk (not_le.2 (h2 k hlt))

theorem triple_maxStep [NeZero d] {F : State → Prop} {a : ℕ} {y : Fin d → ℤ} {t : ℕ}
    (h70 : VarStable F 70) (h76 : VarStable F 76) (h77 : VarStable F 77) (h78 : VarStable F 78)
    (hy : ∀ σ, F σ → Slot d a y σ) (hyQ : ∀ t, |y t| ≤ Q) (ht : t < d) (hdQ : d < Q) :
    Triple Q base (maxStep a) (fun σ => ∃ τ, MaxState F y t τ ∧ σ = τ.write 1 70 t)
      (MaxState F y (t + 1)) 300 := by
  set u := y ⟨t, ht⟩ with hu
  have s1 : Triple Q base (.assign 78 (.get a (.var 70)))
      (fun σ => ∃ τ, MaxState F y t τ ∧ σ = τ.write 1 70 t)
      (fun σ => (MaxState F y t σ ∧ σ.arrays 1 70 = t) ∧ σ.arrays 1 78 = u) 30 := by
    refine (Triple.assign fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨τ, ⟨hF, p, h77', h0, hpos⟩, rfl⟩ := hσ
    have hF' := h70 τ (t : ℤ) hF
    have e70 : (τ.write 1 70 t).arrays 1 70 = t := write_var_self _ _ _
    have ew : (τ.write 1 70 t).arrays (a + 2) t = u := hy _ hF' ⟨t, ht⟩
    rw [Term.val_get_nat a (Term.val_var_nat e70) (by omega), ew]
    refine ⟨⟨⟨h78 _ _ hF', p, ?_, fun h => ?_, fun h => ?_⟩, ?_⟩, write_var_self _ _ _⟩
    · rw [write_var_ne (by decide), write_var_ne (by decide)]
      exact h77'
    · rw [write_var_ne (by decide), write_var_ne (by decide)]
      exact h0 h
    · rw [write_var_ne (by decide), write_var_ne (by decide)]
      exact hpos h
    · rw [write_var_ne (by decide)]
      exact e70
  have s2 : Triple Q base (.cond (.lt (.var 78) 0) (.assign 78 (0 - .var 78)) .skip)
      (fun σ => (MaxState F y t σ ∧ σ.arrays 1 70 = t) ∧ σ.arrays 1 78 = u)
      (fun σ => (MaxState F y t σ ∧ σ.arrays 1 70 = t) ∧ σ.arrays 1 78 = (u.natAbs : ℤ))
      100 := by
    refine (Triple.cond (Triple.assign fun σ hσ => ?_) (Triple.skip.mono (fun σ hσ => ?_)
      (fun _ h => h) le_rfl)).mono (fun _ h => h) (fun _ h => h) (by
        simp [Expression.length])
    · obtain ⟨⟨⟨⟨hF, p, h77', h0, hpos⟩, h70'⟩, h78'⟩, hlt⟩ := hσ
      simp only [Term.val_lt, Term.val_var, h78', Term.val_ofNat] at hlt
      have hneg : u < 0 := by
        have := lt_of_ite_ne hlt
        omega
      have hv : (0 - Term.var 78).val Q base σ = -u := by
        rw [val_sub_int (x := ((0 : ℕ) : ℤ)) (y := u) (Term.val_ofNat 0) (val_var_int h78')
          (by rw [Nat.cast_zero, zero_sub, abs_neg]; exact hyQ _), Nat.cast_zero, zero_sub]
      rw [hv]
      refine ⟨⟨⟨h78 _ _ hF, p, ?_, fun h => ?_, fun h => ?_⟩, ?_⟩, by rw [write_var_self]; omega⟩
      · rw [write_var_ne (by decide)]
        exact h77'
      · rw [write_var_ne (by decide)]
        exact h0 h
      · rw [write_var_ne (by decide)]
        exact hpos h
      · rw [write_var_ne (by decide)]
        exact h70'
    · obtain ⟨⟨h, h78'⟩, hlt⟩ := hσ
      simp only [Term.val_lt, Term.val_var, h78', Term.val_ofNat] at hlt
      have hpos : 0 ≤ u := by
        have := not_lt_of_ite_eq hlt
        omega
      exact ⟨h, by rw [h78']; omega⟩
  have s3 : Triple Q base
      (.cond (.lt (.var 76) (.var 78)) (.seq (.assign 76 (.var 78)) (.assign 77 (.var 70))) .skip)
      (fun σ => (MaxState F y t σ ∧ σ.arrays 1 70 = t) ∧ σ.arrays 1 78 = (u.natAbs : ℤ))
      (MaxState F y (t + 1)) 100 := by
    refine Triple.split (P₁ := fun σ => ((MaxState F y t σ ∧ σ.arrays 1 70 = t) ∧
        σ.arrays 1 78 = (u.natAbs : ℤ)) ∧ σ.arrays 1 76 < (u.natAbs : ℤ))
      (P₂ := fun σ => ((MaxState F y t σ ∧ σ.arrays 1 70 = t) ∧
        σ.arrays 1 78 = (u.natAbs : ℤ)) ∧ ¬ σ.arrays 1 76 < (u.natAbs : ℤ))
      (fun σ h => (em _).elim (fun h' => Or.inl ⟨h, h'⟩) fun h' => Or.inr ⟨h, h'⟩) ?_ ?_
    · refine (Triple.cond_true (T := 30) (fun σ hσ => ?_) (fun σ hσ => ?_)).mono (fun _ h => h)
        (fun _ h => h) (by simp [Expression.length])
      · obtain ⟨⟨_, h78'⟩, hc⟩ := hσ
        simp only [Term.val_lt, Term.val_var, h78']
        rw [ite_eq_left hc]
        exact one_ne_zero
      obtain ⟨⟨⟨⟨hF, p, -, -, hpos⟩, h70'⟩, h78'⟩, hc⟩ := hσ
      simp only [Command.exec_seq, Command.exec_assign, Command.cost,
        Term.val_var]
      rw [h78', write_var_ne (show (70 : ℕ) ≠ 76 by decide), h70']
      refine ⟨⟨h77 _ _ (h76 _ _ hF), ⟨t, ht⟩, write_var_self _ _ _, fun h => absurd h (by omega),
        fun _ => ⟨?_, Nat.lt_succ_self t, fun k hk => ?_, fun k hk => ?_⟩⟩, by
          simp [Expression.length]⟩
      · rw [write_var_ne (by decide), write_var_self]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · obtain ⟨e76, -, hle, -⟩ := hpos (by omega)
          have := hle k hk
          rw [e76] at hc
          rw [← hu]
          omega
        · have e : k = ⟨t, ht⟩ := Fin.ext hk
          rw [e]
      · have hk' : k.1 < t := Fin.lt_def.1 hk
        obtain ⟨e76, -, hle, -⟩ := hpos (by omega)
        have := hle k hk'
        rw [e76] at hc
        rw [← hu]
        omega
    · refine (Triple.cond_false (fun σ hσ => ?_) (Triple.skip.mono (fun σ hσ => ?_)
        (fun _ h => h) le_rfl)).mono (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
      · obtain ⟨⟨_, h78'⟩, hc⟩ := hσ
        simp only [Term.val_lt, Term.val_var, h78']
        exact ite_eq_right hc
      obtain ⟨⟨⟨⟨hF, p, h77', h0, hpos⟩, -⟩, -⟩, hc⟩ := hσ
      have ht0 : 0 < t := by
        by_contra h
        have := h0 (by omega)
        rw [this] at hc
        omega
      obtain ⟨e76, hpt, hle, hlt⟩ := hpos ht0
      refine ⟨hF, p, h77', fun h => absurd h (by omega), fun _ => ⟨e76, by omega,
        fun k hk => ?_, hlt⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
      · exact hle k hk
      · have e : k = ⟨t, ht⟩ := Fin.ext hk
        rw [e]
        rw [e76] at hc
        rw [← hu]
        omega
  exact (s1.seq (s2.seq s3)).mono (fun _ h => h) (fun _ h => h) (by omega)

theorem triple_max [NeZero d] {F : State → Prop} {a : ℕ} {y : Fin d → ℤ}
    (h70 : VarStable F 70) (h76 : VarStable F 76) (h77 : VarStable F 77) (h78 : VarStable F 78)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hy : ∀ σ, F σ → Slot d a y σ)
    (hyQ : ∀ t, |y t| ≤ Q) (hdQ : d < Q) :
    Triple Q base (maxCommand a) F
      (fun σ => F σ ∧ σ.arrays 1 77 = ((maxIndex y : Fin d) : ℕ)) (100 + d * 400) := by
  have h1 : Triple Q base (.seq (.assign 76 (0 - 1)) (.assign 77 0)) F (MaxState F y 0) 50 := by
    intro σ hσ
    refine ⟨⟨h77 _ _ (h76 _ _ hσ), ⟨0, NeZero.pos d⟩, ?_, fun _ => ?_, fun h => absurd h
      (lt_irrefl 0)⟩, by simp [Command.cost, Expression.length]⟩
    · simp only [Command.exec_seq, Command.exec_assign]
      rw [write_var_self, Term.val_ofNat, Nat.cast_zero]
    · simp only [Command.exec_seq, Command.exec_assign]
      rw [write_var_ne (by decide), write_var_self, Term.val_sub, Term.val_ofNat,
        Term.val_ofNat, wrap_of_abs_le (by norm_num; omega)]
      norm_num
  have h2 := Triple.loop (Q := Q) (base := base) (k := 70) (e := inputDim) (N := d)
    (b := maxStep a) (T := 300) (P := MaxState F y 0) (I := MaxState F y)
    (fun σ h => by rw [hd σ h.1, Int.toNat_natCast]) (fun σ h => h)
    fun t ht => triple_maxStep h70 h76 h77 h78 hy hyQ ht hdQ
  refine (h1.seq h2).mono (fun _ h => h) (fun σ h => ?_) ?_
  · obtain ⟨hF, p, h77', -, hpos⟩ := h
    obtain ⟨-, -, hle, hlt⟩ := hpos (NeZero.pos d)
    exact ⟨hF, by rw [h77', maxIndex_eq_of (fun k => hle k k.2) hlt]⟩
  · simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
      length_systemCell]
    omega

end B0180.Ram
