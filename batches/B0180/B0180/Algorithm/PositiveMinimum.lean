module

public import B0180.Algorithm.Scan

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base R : ℕ}

def PositiveMinimum (f : ℕ → ℤ) (i : ℕ) (v : ℤ) : Prop :=
  ∀ z : ℤ, 0 < v ∧ v ≤ z ↔ ∃ j < i, 0 < f j ∧ f j ≤ z

theorem positiveMinimum_succ {f : ℕ → ℤ} {i : ℕ} {u v : ℤ}
    (hu : PositiveMinimum f i u)
    (hv : ∀ z : ℤ, 0 < v ∧ v ≤ z ↔ (0 < u ∧ u ≤ z) ∨ (0 < f i ∧ f i ≤ z)) :
    PositiveMinimum f (i + 1) v := by
  intro z
  rw [hv, hu]
  constructor
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨i, by omega, h⟩
  · rintro ⟨j, hj, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr h

def updateMinimum : Command :=
  .cond (.lt 0 (.var 96))
    (.cond (.lt 0 (.var 97))
      (.cond (.lt (.var 96) (.var 97)) (.assign 97 (.var 96)) .skip)
      (.assign 97 (.var 96))) .skip

def minimumCommand (test : Command) : Command :=
  .seq (.assign 97 0) (.loop 94 (.var 95)
    (.seq (.seq (decodeCommand 9 (.var 90) (.var 94)) test) updateMinimum))

theorem triple_updateMinimum {F : State → Prop} (h97 : VarStable F 97) (f : ℕ → ℤ) (i : ℕ) :
    Triple Q base updateMinimum
      (fun σ => (F σ ∧ PositiveMinimum f i (σ.arrays 1 97)) ∧ σ.arrays 1 96 = f i)
      (fun σ => F σ ∧ PositiveMinimum f (i + 1) (σ.arrays 1 97)) 100 := by
  intro σ h
  obtain ⟨⟨hf, hm⟩, he⟩ := h
  simp only [updateMinimum, Command.exec_cond, Command.cost_cond, Term.val_lt, Term.val_var,
    Term.val_ofNat, Nat.cast_zero, he, Command.exec_assign, Command.exec_skip,
    Term.toExpression_lt, Term.toExpression_ofNat, Term.toExpression_var, Expression.length]
  split_ifs <;> simp only [Command.cost, Term.toExpression_var, Expression.length] <;>
    first
    | solve | omega
    | refine ⟨⟨h97 σ _ hf, positiveMinimum_succ hm ?_⟩, by decide⟩
      rw [write_var_self]
      intro z
      omega
    | refine ⟨⟨hf, positiveMinimum_succ hm ?_⟩, by decide⟩
      intro z
      omega

theorem triple_minimum {F : State → Prop} {g : (Fin d → ℤ) → ℤ} {test : Command} {T : ℕ}
    (hf : ScanFrame F) (h97 : VarStable F 97) (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (hR : ∀ σ, F σ → σ.arrays 1 90 = R)
    (hN : ∀ σ, F σ → σ.arrays 1 95 = ((2 * R + 1) ^ d : ℕ))
    (htest : ∀ w ∈ box R, Triple Q base test (fun σ => F σ ∧ Slot d 9 w σ)
      (fun σ => F σ ∧ σ.arrays 1 96 = g w) T)
    (hs : test.writesVar 97 = false) (hRQ : 2 * R + 1 ≤ Q) (hdQ : d < Q) :
    Triple Q base (minimumCommand test) F
      (fun σ => F σ ∧ ∀ z : ℤ, 0 < σ.arrays 1 97 ∧ σ.arrays 1 97 ≤ z ↔
        ∃ w ∈ box R, 0 < g w ∧ g w ≤ z)
      (100 + (2 * R + 1) ^ d * (T + 300 + d * 400)) := by
  let f := fun j => g (boxVec R j)
  let I := fun i σ => F σ ∧ PositiveMinimum f i (σ.arrays 1 97)
  have init : Triple Q base (.assign 97 0) F (I 0) 8 := by
    refine Triple.assign fun σ h => ⟨h97 σ _ h, fun z => ?_⟩
    rw [write_var_self]
    simp
  have iv : ∀ i k, VarStable F k → k ≠ 97 → VarStable (I i) k := by
    intro i k hk hne σ v h
    exact ⟨hk σ v h.1, by rw [write_var_ne hne.symm]; exact h.2⟩
  have step : ∀ i < (2 * R + 1) ^ d, Triple Q base
      (.seq (.seq (decodeCommand 9 (.var 90) (.var 94)) test) updateMinimum)
      (fun σ => ∃ τ, I i τ ∧ σ = τ.write 1 94 i) (I (i + 1)) (T + 250 + d * 400) := by
    intro i _
    let G := fun σ => I i σ ∧ σ.arrays 1 94 = i
    have ga : ArrayStable (I i) 9 := fun σ j v h =>
      ⟨hf.a9 σ j v h.1, by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩
    have dec := triple_decode (F := G) (a := 9) (R := .var 90) (idx := .var 94)
      ((iv i 70 hf.v70 (by decide)).and (varStable_var (by decide) _))
      ((iv i 71 hf.v71 (by decide)).and (varStable_var (by decide) _))
      (ga.and (arrayStable_var _ _ _)) (fun σ h => hd σ h.1.1)
      (fun σ h => val_var_int (hR σ h.1.1)) (fun _ h => Term.val_var_nat h.2) hRQ hdQ
    have testStep : Triple Q base test (fun σ => G σ ∧ Slot d 9 (boxVec R i) σ)
        (fun σ => I i σ ∧ σ.arrays 1 96 = f i) T := by
      intro σ h
      obtain ⟨⟨hf', he⟩, hc⟩ := htest _ (boxVec_mem R i) σ ⟨h.1.1.1, h.2⟩
      exact ⟨⟨⟨hf', by rw [Command.exec_var_eq test 97 hs]; exact h.1.1.2⟩, he⟩, hc⟩
    refine ((dec.seq testStep).seq (triple_updateMinimum h97 f i)).mono
      (fun σ h => ?_) (fun _ h => h)
      (by simp only [Term.toExpression_var, Expression.length]; omega)
    obtain ⟨τ, hτ, rfl⟩ := h
    exact ⟨iv i 94 hf.v94 (by decide) τ _ hτ, write_var_self _ _ _⟩
  have loop := Triple.loop (k := 94) (e := .var 95) (P := I 0) (I := I)
    (fun σ h => by rw [Term.val_var, hN σ h.1, Int.toNat_natCast]) (fun _ h => h) step
  refine (init.seq loop).mono (fun _ h => h) (fun σ h => ⟨h.1, fun z => ?_⟩) ?_
  · rw [h.2 z]
    constructor
    · rintro ⟨j, -, hj⟩
      exact ⟨_, boxVec_mem R j, hj⟩
    · rintro ⟨w, hw, hgw⟩
      obtain ⟨j, hj, rfl⟩ := exists_boxVec hw
      exact ⟨j, hj, hgw⟩
  · simp only [Term.toExpression_var, Expression.length]
    have := Nat.mul_le_mul_left ((2 * R + 1) ^ d)
      (show 47 + (T + 250 + d * 400) ≤ T + 300 + d * 400 by omega)
    omega

end B0180.Ram
