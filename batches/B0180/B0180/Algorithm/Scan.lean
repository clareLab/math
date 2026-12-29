module

public import B0180.Algorithm.Elim
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d Q base : ℕ}

namespace Triple

variable {p a b : Command} {P P₁ P₂ R : State → Prop} {T : ℕ} {e : Term}

theorem split (hP : ∀ σ, P σ → P₁ σ ∨ P₂ σ) (h₁ : Triple Q base p P₁ R T)
    (h₂ : Triple Q base p P₂ R T) : Triple Q base p P R T := fun σ hσ =>
  (hP σ hσ).elim (h₁ σ) (h₂ σ)

theorem cond_true (hc : ∀ σ, P σ → e.val Q base σ ≠ 0) (h : Triple Q base a P R T) :
    Triple Q base (.cond e a b) P R (e.toExpression.length + 1 + T) := by
  intro σ hσ
  rw [Command.exec_cond, Command.cost_cond, ite_eq_left (hc σ hσ), ite_eq_left (hc σ hσ)]
  exact ⟨(h σ hσ).1, by have := (h σ hσ).2; omega⟩

theorem cond_false (hc : ∀ σ, P σ → e.val Q base σ = 0) (h : Triple Q base b P R T) :
    Triple Q base (.cond e a b) P R (e.toExpression.length + 2 + T) := by
  intro σ hσ
  rw [Command.exec_cond, Command.cost_cond, ite_eq_right (not_not.2 (hc σ hσ)),
    ite_eq_right (not_not.2 (hc σ hσ))]
  exact ⟨(h σ hσ).1, by have := (h σ hσ).2; omega⟩

end Triple

def NormLexLe (u w : Fin d → ℤ) : Prop := nrm u < nrm w ∨ (nrm u = nrm w ∧ toLex u ≤ toLex w)

def NormLexLt (u w : Fin d → ℤ) : Prop := nrm u < nrm w ∨ (nrm u = nrm w ∧ toLex u < toLex w)

theorem normLexLe_refl (u : Fin d → ℤ) : NormLexLe u u := Or.inr ⟨rfl, le_rfl⟩

theorem NormLexLe.trans {u v w : Fin d → ℤ} (h1 : NormLexLe u v) (h2 : NormLexLe v w) :
    NormLexLe u w := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

theorem NormLexLt.le {u w : Fin d → ℤ} (h : NormLexLt u w) : NormLexLe u w :=
  h.elim Or.inl fun h => Or.inr ⟨h.1, h.2.le⟩

theorem normLexLe_of_not_lt {u w : Fin d → ℤ} (h : ¬ NormLexLt u w) : NormLexLe w u := by
  rcases lt_trichotomy (nrm u) (nrm w) with h1 | h1 | h1
  · exact absurd (Or.inl h1) h
  · exact Or.inr ⟨h1.symm, not_lt.1 fun h2 => h (Or.inr ⟨h1, h2⟩)⟩
  · exact Or.inl h1

def ScanVals (P : (Fin d → ℤ) → Prop) (R k : ℕ) (f b m : ℤ) : Prop :=
  (f = 0 ∧ ∀ j < k, ¬ P (boxVec R j)) ∨
    (f = 1 ∧ ∃ j₀ < k, b = j₀ ∧ P (boxVec R j₀) ∧ m = nrm (boxVec (d := d) R j₀) ∧
      ∀ j < k, P (boxVec R j) → NormLexLe (d := d) (boxVec R j₀) (boxVec R j))

def ScanInv (F : State → Prop) (P : (Fin d → ℤ) → Prop) (R k : ℕ) (σ : State) : Prop :=
  F σ ∧ ScanVals P R k (σ.arrays 1 91) (σ.arrays 1 92) (σ.arrays 1 93)

theorem ScanInv.write_var {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k j : ℕ} {σ : State}
    (h : ScanInv F P R k σ) (hF : VarStable F j) (h1 : j ≠ 91) (h2 : j ≠ 92) (h3 : j ≠ 93)
    (v : ℤ) : ScanInv F P R k (σ.write 1 j v) :=
  ⟨hF _ _ h.1, by rw [write_var_ne h1.symm, write_var_ne h2.symm, write_var_ne h3.symm]; exact h.2⟩

theorem ScanInv.write_array {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k j : ℕ}
    {σ : State} (h : ScanInv F P R k σ) (hF : ArrayStable F j) (i : ℕ) (v : ℤ) :
    ScanInv F P R k (σ.write (j + 2) i v) := by
  refine ⟨hF _ _ _ h.1, ?_⟩
  have e : ∀ c, (σ.write (j + 2) i v).arrays 1 c = σ.arrays 1 c := fun c => by
    rw [State.write_arrays, ite_eq_right (by omega)]
  rw [e, e, e]
  exact h.2

theorem varStable_scanInv {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k j : ℕ}
    (hF : VarStable F j) (h1 : j ≠ 91) (h2 : j ≠ 92) (h3 : j ≠ 93) :
    VarStable (ScanInv F P R k) j := fun _ v h => h.write_var hF h1 h2 h3 v

theorem arrayStable_scanInv {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k j : ℕ}
    (hF : ArrayStable F j) : ArrayStable (ScanInv F P R k) j := fun _ i v h =>
  h.write_array hF i v

def scanUpdate : Command := .seq (.assign 91 1) (.seq (.assign 92 (.var 94)) (.assign 93 (.var 72)))

theorem triple_scanUpdate {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k : ℕ}
    {w : Fin d → ℤ} (h91 : VarStable F 91) (h92 : VarStable F 92) (h93 : VarStable F 93)
    (hv : ScanVals P R (k + 1) 1 k (nrm w)) :
    Triple Q base scanUpdate (fun σ => F σ ∧ σ.arrays 1 94 = k ∧ σ.arrays 1 72 = nrm w)
      (ScanInv F P R (k + 1)) 40 := by
  have a1 : Triple Q base (.assign 91 1)
      (fun σ => F σ ∧ σ.arrays 1 94 = k ∧ σ.arrays 1 72 = nrm w)
      (fun σ => (F σ ∧ σ.arrays 1 94 = k ∧ σ.arrays 1 72 = nrm w) ∧ σ.arrays 1 91 = 1) 8 :=
    Triple.assign fun σ h => ⟨⟨h91 _ _ h.1, (write_var_ne (by decide) _).trans h.2.1,
      (write_var_ne (by decide) _).trans h.2.2⟩, by rw [write_var_self]; rfl⟩
  have a2 : Triple Q base (.assign 92 (.var 94))
      (fun σ => (F σ ∧ σ.arrays 1 94 = k ∧ σ.arrays 1 72 = nrm w) ∧ σ.arrays 1 91 = 1)
      (fun σ => ((F σ ∧ σ.arrays 1 72 = nrm w) ∧ σ.arrays 1 91 = 1) ∧ σ.arrays 1 92 = k) 14 :=
    Triple.assign fun σ h => ⟨⟨⟨h92 _ _ h.1.1, (write_var_ne (by decide) _).trans h.1.2.2⟩,
      (write_var_ne (by decide) _).trans h.2⟩, by rw [write_var_self, Term.val_var, h.1.2.1]⟩
  have a3 : Triple Q base (.assign 93 (.var 72))
      (fun σ => ((F σ ∧ σ.arrays 1 72 = nrm w) ∧ σ.arrays 1 91 = 1) ∧ σ.arrays 1 92 = k)
      (ScanInv F P R (k + 1)) 14 :=
    Triple.assign fun σ h => ⟨h93 _ _ h.1.1.1, by
      rw [write_var_ne (by decide), write_var_ne (by decide), write_var_self, h.1.2, h.2,
        Term.val_var, h.1.1.2]
      exact hv⟩
  exact (a1.seq (a2.seq a3)).mono (fun _ h => h) (fun _ h => h) (by omega)

def scanCompare : Command :=
  .cond (.var 91)
    (.cond (Term.lt (.var 72) (.var 93)) scanUpdate
      (.cond (Term.eq (.var 72) (.var 93))
        (.seq (decodeCommand 11 (.var 90) (.var 92))
          (.seq (lexCommand 9 11) (.cond (.var 74) scanUpdate .skip)))
        .skip))
    scanUpdate

def scanBody (test : Command) : Command :=
  .seq (decodeCommand 9 (.var 90) (.var 94))
    (.seq test (.cond (.var 96) (.seq (normCommand 9) scanCompare) .skip))

def scanCommand (test : Command) : Command :=
  .seq (.seq (.assign 91 0) (.seq (.assign 92 0) (.assign 93 0)))
    (.loop 94 (.var 95) (scanBody test))

structure ScanFrame (F : State → Prop) : Prop where
  v70 : VarStable F 70
  v71 : VarStable F 71
  v72 : VarStable F 72
  v73 : VarStable F 73
  v74 : VarStable F 74
  v75 : VarStable F 75
  v91 : VarStable F 91
  v92 : VarStable F 92
  v93 : VarStable F 93
  v94 : VarStable F 94
  a9 : ArrayStable F 9
  a11 : ArrayStable F 11

def CompareState (F : State → Prop) (P : (Fin d → ℤ) → Prop) (R k : ℕ) (σ : State) : Prop :=
  ((ScanInv F P R k σ ∧ σ.arrays 1 94 = k) ∧ Slot d 9 (boxVec R k) σ) ∧
    σ.arrays 1 72 = nrm (boxVec (d := d) R k)

theorem CompareState.var {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k j : ℕ} {σ : State}
    (h : CompareState F P R k σ) (hF : VarStable F j) (h1 : j ≠ 91) (h2 : j ≠ 92)
    (h3 : j ≠ 93) (h4 : j ≠ 94) (h5 : j ≠ 72) (v : ℤ) : CompareState F P R k (σ.write 1 j v) :=
  ⟨⟨⟨h.1.1.1.write_var hF h1 h2 h3 v, (write_var_ne h4.symm v).trans h.1.1.2⟩,
    varStable_slot 9 _ j _ _ h.1.2⟩, (write_var_ne h5.symm v).trans h.2⟩

theorem CompareState.array11 {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k : ℕ} {σ : State}
    (h : CompareState F P R k σ) (hF : ArrayStable F 11) (i : ℕ) (v : ℤ) :
    CompareState F P R k (σ.write (11 + 2) i v) := by
  refine ⟨⟨⟨h.1.1.1.write_array hF i v, ?_⟩, arrayStable_slot (by decide) _ _ _ _ h.1.2⟩, ?_⟩
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h.1.1.2
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h.2

theorem scanVals_new {P : (Fin d → ℤ) → Prop} {R k j₀ : ℕ} (hk : P (boxVec R k))
    (hlt : NormLexLt (boxVec (d := d) R k) (boxVec R j₀))
    (hmin : ∀ j < k, P (boxVec R j) → NormLexLe (d := d) (boxVec R j₀) (boxVec R j)) :
    ScanVals P R (k + 1) 1 k (nrm (boxVec (d := d) R k)) := by
  refine Or.inr ⟨rfl, k, Nat.lt_succ_self k, rfl, hk, rfl, fun j hj hPj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
  · exact hlt.le.trans (hmin j h hPj)
  · rw [h]
    exact normLexLe_refl _

theorem scanVals_keep {P : (Fin d → ℤ) → Prop} {R k j₀ : ℕ} {b m : ℤ}
    (hj₀ : j₀ < k) (hb : b = j₀) (hP : P (boxVec R j₀)) (hm : m = nrm (boxVec (d := d) R j₀))
    (hle : NormLexLe (boxVec (d := d) R j₀) (boxVec R k))
    (hmin : ∀ j < k, P (boxVec R j) → NormLexLe (d := d) (boxVec R j₀) (boxVec R j)) :
    ScanVals P R (k + 1) 1 b m := by
  refine Or.inr ⟨rfl, j₀, by omega, hb, hP, hm, fun j hj hPj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
  · exact hmin j h hPj
  · rw [h]
    exact hle


def FoundState (F : State → Prop) (P : (Fin d → ℤ) → Prop) (R k j₀ : ℕ) (σ : State) : Prop :=
  CompareState F P R k σ ∧ j₀ < k ∧ σ.arrays 1 91 = 1 ∧ σ.arrays 1 92 = j₀ ∧
    P (boxVec R j₀) ∧ σ.arrays 1 93 = nrm (boxVec (d := d) R j₀) ∧
    ∀ j < k, P (boxVec R j) → NormLexLe (d := d) (boxVec R j₀) (boxVec R j)

theorem varStable_foundState {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k j₀ j : ℕ}
    (hF : VarStable F j) (h1 : j ≠ 91) (h2 : j ≠ 92) (h3 : j ≠ 93) (h4 : j ≠ 94)
    (h5 : j ≠ 72) : VarStable (FoundState F P R k j₀) j := fun _ v h =>
  ⟨h.1.var hF h1 h2 h3 h4 h5 v, h.2.1, (write_var_ne h1.symm v).trans h.2.2.1,
    (write_var_ne h2.symm v).trans h.2.2.2.1, h.2.2.2.2.1,
    (write_var_ne h3.symm v).trans h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem arrayStable_foundState {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k j₀ : ℕ}
    (hF : ArrayStable F 11) : ArrayStable (FoundState F P R k j₀) 11 := fun σ i v h => by
  have e : ∀ c, (σ.write (11 + 2) i v).arrays 1 c = σ.arrays 1 c := fun c => by
    rw [State.write_arrays, ite_eq_right (by omega)]
  exact ⟨h.1.array11 hF i v, h.2.1, (e 91).trans h.2.2.1, (e 92).trans h.2.2.2.1,
    h.2.2.2.2.1, (e 93).trans h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem varStable_const {F : State → Prop} {j : ℕ} (hF : VarStable F j) (A : Prop) :
    VarStable (fun σ => F σ ∧ A) j := fun σ v h => ⟨hF σ v h.1, h.2⟩

theorem arrayStable_const {F : State → Prop} {j : ℕ} (hF : ArrayStable F j) (A : Prop) :
    ArrayStable (fun σ => F σ ∧ A) j := fun σ i v h => ⟨hF σ i v h.1, h.2⟩

theorem keep_scanInv {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k j₀ : ℕ} {σ : State}
    (h : FoundState F P R k j₀ σ)
    (hle : NormLexLe (boxVec (d := d) R j₀) (boxVec R k)) : ScanInv F P R (k + 1) σ := by
  refine ⟨h.1.1.1.1.1, ?_⟩
  rw [h.2.2.1]
  exact scanVals_keep h.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 hle h.2.2.2.2.2.2

theorem triple_scanFound {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k j₀ : ℕ}
    (hF : ScanFrame F) (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (hR : ∀ σ, F σ → σ.arrays 1 90 = R) (hk : P (boxVec R k)) (hRQ : 2 * R + 1 ≤ Q)
    (hdQ : d < Q) :
    Triple Q base (.cond (Term.lt (.var 72) (.var 93)) scanUpdate
      (.cond (Term.eq (.var 72) (.var 93))
        (.seq (decodeCommand 11 (.var 90) (.var 92))
          (.seq (lexCommand 9 11) (.cond (.var 74) scanUpdate .skip)))
        .skip))
      (FoundState F P R k j₀) (ScanInv F P R (k + 1)) (400 + d * 700) := by
  have hup : ∀ σ, FoundState F P R k j₀ σ →
      NormLexLt (boxVec (d := d) R k) (boxVec R j₀) →
      ScanInv F P R (k + 1) (scanUpdate.exec Q base σ) ∧ scanUpdate.cost Q base σ ≤ 40 :=
    fun σ h hlt => triple_scanUpdate hF.v91 hF.v92 hF.v93
      (scanVals_new hk hlt h.2.2.2.2.2.2) σ ⟨h.1.1.1.1.1, h.1.1.1.2, h.1.2⟩
  refine Triple.split (P₁ := fun σ => FoundState F P R k j₀ σ ∧
      nrm (boxVec (d := d) R k) < nrm (boxVec (d := d) R j₀))
    (P₂ := fun σ => FoundState F P R k j₀ σ ∧
      ¬ nrm (boxVec (d := d) R k) < nrm (boxVec (d := d) R j₀))
    (fun σ h => (em _).elim (fun h' => Or.inl ⟨h, h'⟩) fun h' => Or.inr ⟨h, h'⟩) ?_ ?_
  · refine (Triple.cond_true (fun σ hσ => ?_) (fun σ hσ => hup σ hσ.1 (Or.inl hσ.2))).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length]; omega)
    obtain ⟨h, hlt⟩ := hσ
    simp only [Term.val_lt, Term.val_var, h.1.2, h.2.2.2.2.2.1]
    rw [ite_eq_left (by exact_mod_cast hlt)]
    exact one_ne_zero
  · refine (Triple.cond_false (T := 300 + d * 650) (fun σ hσ => ?_) ?_).mono (fun _ h => h)
      (fun _ h => h)
      (by simp only [Term.toExpression_lt, Term.toExpression_var, Expression.length]; omega)
    · obtain ⟨h, hlt⟩ := hσ
      simp only [Term.val_lt, Term.val_var, h.1.2, h.2.2.2.2.2.1]
      exact ite_eq_right (by exact_mod_cast hlt)
    refine Triple.split (P₁ := fun σ => (FoundState F P R k j₀ σ ∧
        ¬ nrm (boxVec (d := d) R k) < nrm (boxVec (d := d) R j₀)) ∧
        nrm (boxVec (d := d) R k) = nrm (boxVec (d := d) R j₀))
      (P₂ := fun σ => (FoundState F P R k j₀ σ ∧
        ¬ nrm (boxVec (d := d) R k) < nrm (boxVec (d := d) R j₀)) ∧
        nrm (boxVec (d := d) R k) ≠ nrm (boxVec (d := d) R j₀))
      (fun σ h => (em _).elim (fun h' => Or.inl ⟨h, h'⟩) fun h' => Or.inr ⟨h, h'⟩) ?_ ?_
    · refine (Triple.cond_true (T := 210 + d * 620) (fun σ hσ => ?_) ?_).mono (fun _ h => h)
        (fun _ h => h) (by simp only [Term.toExpression_eq, Term.toExpression_var,
          Expression.length]; omega)
      · obtain ⟨⟨h, _⟩, heq⟩ := hσ
        simp only [Term.val_eq, Term.val_var, h.1.2, h.2.2.2.2.2.1]
        rw [ite_eq_left (by exact_mod_cast heq)]
        exact one_ne_zero
      set G : State → Prop := fun σ => (FoundState F P R k j₀ σ ∧
        ¬ nrm (boxVec (d := d) R k) < nrm (boxVec (d := d) R j₀)) ∧
        nrm (boxVec (d := d) R k) = nrm (boxVec (d := d) R j₀) with hG
      have g70 : VarStable G 70 := varStable_const (varStable_const
        (varStable_foundState hF.v70 (by decide) (by decide) (by decide) (by decide)
          (by decide)) _) _
      have g71 : VarStable G 71 := varStable_const (varStable_const
        (varStable_foundState hF.v71 (by decide) (by decide) (by decide) (by decide)
          (by decide)) _) _
      have g11 : ArrayStable G 11 := arrayStable_const (arrayStable_const
        (arrayStable_foundState hF.a11) _) _
      have hdec := triple_decode (F := G) (a := 11) (R := .var 90) (idx := .var 92) (Rn := R)
        (ix := j₀) g70 g71 g11 (fun σ h => hd σ h.1.1.1.1.1.1.1)
        (fun σ h => by rw [Term.val_var]; exact hR σ h.1.1.1.1.1.1.1)
        (fun σ h => by rw [Term.val_var]; exact h.1.1.2.2.2.1) hRQ hdQ
      set H : State → Prop := fun σ => G σ ∧ Slot d 11 (boxVec R j₀) σ with hH
      have k70 : VarStable H 70 := fun σ v h => ⟨g70 σ v h.1, varStable_slot 11 _ 70 σ v h.2⟩
      have k74 : VarStable H 74 := fun σ v h => ⟨varStable_const (varStable_const
        (varStable_foundState hF.v74 (by decide) (by decide) (by decide) (by decide)
          (by decide)) _) _ σ v h.1, varStable_slot 11 _ 74 σ v h.2⟩
      have k75 : VarStable H 75 := fun σ v h => ⟨varStable_const (varStable_const
        (varStable_foundState hF.v75 (by decide) (by decide) (by decide) (by decide)
          (by decide)) _) _ σ v h.1, varStable_slot 11 _ 75 σ v h.2⟩
      have hlex := triple_lex (F := H) (a := 9) (b := 11) (u := boxVec R k) (w := boxVec R j₀)
        k70 k74 k75 (fun σ h => hd σ h.1.1.1.1.1.1.1.1) (fun σ h => h.1.1.1.1.1.2)
        (fun σ h => h.2) hdQ
      have hlast : Triple Q base (.cond (.var 74) scanUpdate .skip)
          (fun σ => H σ ∧ IsFlag (σ.arrays 1 74) (toLex (boxVec (d := d) R k) <
            toLex (boxVec (d := d) R j₀)))
          (ScanInv F P R (k + 1)) 50 := by
        refine Triple.split (P₁ := fun σ => (H σ ∧ IsFlag (σ.arrays 1 74)
            (toLex (boxVec (d := d) R k) < toLex (boxVec (d := d) R j₀))) ∧
            toLex (boxVec (d := d) R k) < toLex (boxVec (d := d) R j₀))
          (P₂ := fun σ => (H σ ∧ IsFlag (σ.arrays 1 74)
            (toLex (boxVec (d := d) R k) < toLex (boxVec (d := d) R j₀))) ∧
            ¬ toLex (boxVec (d := d) R k) < toLex (boxVec (d := d) R j₀))
          (fun σ h => (em _).elim (fun h' => Or.inl ⟨h, h'⟩) fun h' => Or.inr ⟨h, h'⟩) ?_ ?_
        · refine (Triple.cond_true (fun σ hσ => ?_)
            (fun σ hσ => hup σ hσ.1.1.1.1.1 (Or.inr ⟨hσ.1.1.1.2, hσ.2⟩))).mono
            (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
          rw [Term.val_var, hσ.1.2.1 hσ.2]
          exact one_ne_zero
        · refine (Triple.cond_false (fun σ hσ => hσ.1.2.2 hσ.2)
            (Triple.skip.mono (fun σ hσ => keep_scanInv hσ.1.1.1.1.1
              (normLexLe_of_not_lt fun h' => h'.elim hσ.1.1.1.1.2 fun h'' => hσ.2 h''.2))
              (fun _ h => h) le_rfl)).mono (fun _ h => h) (fun _ h => h)
            (by simp [Expression.length])
      exact (hdec.seq (hlex.seq hlast)).mono (fun _ h => h) (fun _ h => h) (by
        simp only [Term.toExpression_var, Expression.length]
        omega)
    · refine (Triple.cond_false (fun σ hσ => ?_) (Triple.skip.mono
        (fun σ hσ => keep_scanInv hσ.1.1 (Or.inl (by have := hσ.1.2; have := hσ.2; omega)))
        (fun _ h => h) le_rfl)).mono (fun _ h => h) (fun _ h => h)
        (by simp only [Term.toExpression_eq, Term.toExpression_var, Expression.length]; omega)
      obtain ⟨⟨h, _⟩, hne⟩ := hσ
      simp only [Term.val_eq, Term.val_var, h.1.2, h.2.2.2.2.2.1]
      exact ite_eq_right (by exact_mod_cast hne)

theorem triple_scanCompare {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k : ℕ}
    (hF : ScanFrame F) (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (hR : ∀ σ, F σ → σ.arrays 1 90 = R) (hk : P (boxVec R k)) (hRQ : 2 * R + 1 ≤ Q)
    (hdQ : d < Q) :
    Triple Q base scanCompare (CompareState F P R k) (ScanInv F P R (k + 1))
      (500 + d * 700) := by
  refine Triple.split (P₁ := fun σ => CompareState F P R k σ ∧ σ.arrays 1 91 = 0 ∧
      ∀ j < k, ¬ P (boxVec R j))
    (P₂ := fun σ => ∃ j₀, FoundState F P R k j₀ σ) (fun σ hσ => ?_) ?_ ?_
  · rcases hσ.1.1.1.2 with ⟨h0, hn⟩ | ⟨h1, j₀, hj₀, hb, hP, hm, hmin⟩
    · exact Or.inl ⟨hσ, h0, hn⟩
    · exact Or.inr ⟨j₀, hσ, hj₀, h1, hb, hP, hm, hmin⟩
  · refine (Triple.cond_false (fun σ hσ => hσ.2.1) (fun σ hσ => triple_scanUpdate hF.v91
      hF.v92 hF.v93 ?_ σ ⟨hσ.1.1.1.1.1, hσ.1.1.1.2, hσ.1.2⟩)).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length]; omega)
    refine Or.inr ⟨rfl, k, Nat.lt_succ_self k, rfl, hk, rfl, fun j hj hPj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact absurd hPj (hσ.2.2 j h)
    · rw [h]
      exact normLexLe_refl _
  · refine Triple.exists_pre fun j₀ => ?_
    refine (Triple.cond_true (fun σ hσ => ?_) (triple_scanFound hF hd hR hk hRQ hdQ)).mono
      (fun _ h => h) (fun _ h => h) (by simp only [Term.toExpression_var, Expression.length]; omega)
    rw [Term.val_var, hσ.2.2.1]
    exact one_ne_zero

def ScanResult (P : (Fin d → ℤ) → Prop) (R : ℕ) (f b m : ℤ) : Prop :=
  (f = 0 ∧ ∀ w ∈ box R, ¬ P w) ∨
    (f = 1 ∧ ∃ j₀ < (2 * R + 1) ^ d, b = j₀ ∧ P (boxVec R j₀) ∧
      m = nrm (boxVec (d := d) R j₀) ∧ minNormLex P = boxVec R j₀)

theorem scanResult_of_vals {P : (Fin d → ℤ) → Prop} {R : ℕ} {f b m : ℤ}
    (h : ScanVals P R ((2 * R + 1) ^ d) f b m) : ScanResult P R f b m := by
  rcases h with ⟨h0, hn⟩ | ⟨h1, j₀, hj₀, hb, hP, hm, hmin⟩
  · refine Or.inl ⟨h0, fun w hw hPw => ?_⟩
    obtain ⟨j, hj, rfl⟩ := exists_boxVec hw
    exact hn j hj hPw
  · refine Or.inr ⟨h1, j₀, hj₀, hb, hP, hm, minNormLex_eq_of_least (boxVec_mem R j₀) hP
      fun u hu hPu => ?_⟩
    obtain ⟨j, hj, rfl⟩ := exists_boxVec hu
    exact hmin j hj hPu

def TestSafe (test : Command) : Prop :=
  test.writesVar 90 = false ∧ test.writesVar 91 = false ∧ test.writesVar 92 = false ∧
    test.writesVar 93 = false ∧ test.writesVar 94 = false ∧ test.writesVar 95 = false

theorem triple_scanBody {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R k T : ℕ}
    {test : Command} (hF : ScanFrame F) (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (hR : ∀ σ, F σ → σ.arrays 1 90 = R)
    (htest : ∀ w ∈ box R, Triple Q base test (fun σ => F σ ∧ Slot d 9 w σ)
      (fun σ => F σ ∧ Slot d 9 w σ ∧ IsFlag (σ.arrays 1 96) (P w)) T)
    (hs : TestSafe test) (hRQ : 2 * R + 1 ≤ Q) (hdQ : d < Q) :
    Triple Q base (scanBody test) (fun σ => ∃ τ, ScanInv F P R k τ ∧ σ = τ.write 1 94 k)
      (ScanInv F P R (k + 1)) (T + 700 + d * 1400) := by
  set w := boxVec (d := d) R k with hw
  set G : State → Prop := fun σ => ScanInv F P R k σ ∧ σ.arrays 1 94 = k with hG
  have g70 : VarStable G 70 := fun σ v h => ⟨h.1.write_var hF.v70 (by decide) (by decide)
    (by decide) v, (write_var_ne (by decide) v).trans h.2⟩
  have g71 : VarStable G 71 := fun σ v h => ⟨h.1.write_var hF.v71 (by decide) (by decide)
    (by decide) v, (write_var_ne (by decide) v).trans h.2⟩
  have g9 : ArrayStable G 9 := fun σ i v h => ⟨h.1.write_array hF.a9 i v, by
    rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩
  have s1 := triple_decode (F := G) (a := 9) (R := .var 90) (idx := .var 94) (Rn := R) (ix := k)
    g70 g71 g9 (fun σ h => hd σ h.1.1) (fun σ h => by rw [Term.val_var]; exact hR σ h.1.1)
    (fun σ h => by rw [Term.val_var]; exact h.2) hRQ hdQ
  have s2 : Triple Q base test (fun σ => G σ ∧ Slot d 9 w σ)
      (fun σ => (G σ ∧ Slot d 9 w σ) ∧ IsFlag (σ.arrays 1 96) (P w)) T := by
    intro σ hσ
    obtain ⟨⟨⟨hFσ, hv⟩, h94⟩, hsl⟩ := hσ
    obtain ⟨⟨hF', hsl', hfl⟩, hc⟩ := htest w (boxVec_mem R k) σ ⟨hFσ, hsl⟩
    have e : ∀ c, test.writesVar c = false → (test.exec Q base σ).arrays 1 c = σ.arrays 1 c :=
      fun c hc => Command.exec_var_eq test c hc σ
    refine ⟨⟨⟨⟨⟨hF', ?_⟩, (by rw [e 94 hs.2.2.2.2.1]; exact h94)⟩, hsl'⟩, hfl⟩, hc⟩
    rw [e 91 hs.2.1, e 92 hs.2.2.1, e 93 hs.2.2.2.1]
    exact hv
  set H : State → Prop := fun σ => G σ ∧ Slot d 9 w σ with hH
  have k70 : VarStable H 70 := fun σ v h => ⟨g70 σ v h.1, varStable_slot 9 _ 70 σ v h.2⟩
  have k72 : VarStable H 72 := fun σ v h => ⟨⟨h.1.1.write_var hF.v72 (by decide) (by decide)
    (by decide) v, (write_var_ne (by decide) v).trans h.1.2⟩, varStable_slot 9 _ 72 σ v h.2⟩
  have k73 : VarStable H 73 := fun σ v h => ⟨⟨h.1.1.write_var hF.v73 (by decide) (by decide)
    (by decide) v, (write_var_ne (by decide) v).trans h.1.2⟩, varStable_slot 9 _ 73 σ v h.2⟩
  have hwQ : ∀ t, |w t| ≤ Q := fun t => by
    have h1 := natAbs_le_nrm w t
    have h2 := mem_box.1 (boxVec_mem (d := d) R k)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans (h2.trans (by omega))
  have s3a := triple_norm (F := H) (a := 9) (w := w) k70 k72 k73 (fun σ h => hd σ h.1.1.1)
    (fun σ h => h.2) hwQ hdQ
  have s3 : Triple Q base (.cond (.var 96) (.seq (normCommand 9) scanCompare) .skip)
      (fun σ => H σ ∧ IsFlag (σ.arrays 1 96) (P w)) (ScanInv F P R (k + 1))
      (600 + d * 1000) := by
    by_cases hP : P w
    · have hc : ∀ σ, H σ ∧ IsFlag (σ.arrays 1 96) (P w) → (Term.var 96).val Q base σ ≠ 0 :=
        fun σ hσ => by
          rw [Term.val_var, hσ.2.1 hP]
          exact one_ne_zero
      refine (Triple.cond_true hc ((s3a.mono (fun σ h => h.1)
          (fun σ h => (h : CompareState F P R k σ)) le_rfl).seq
        (triple_scanCompare hF hd hR hP hRQ hdQ))).mono (fun _ h => h) (fun _ h => h) (by
          simp only [Term.toExpression_var, Expression.length]
          omega)
    · refine (Triple.cond_false (fun σ hσ => hσ.2.2 hP) (Triple.skip.mono
        (fun σ hσ => ?_) (fun _ h => h) le_rfl)).mono (fun _ h => h)
        (fun _ h => h) (by simp [Expression.length]; omega)
      obtain ⟨h, _⟩ := hσ
      refine ⟨h.1.1.1, ?_⟩
      rcases h.1.1.2 with ⟨h0, hn⟩ | ⟨h1, j₀, hj₀, hb, hPj, hm, hmin⟩
      · refine Or.inl ⟨h0, fun j hj hPj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact hn j hj hPj
        · rw [hj] at hPj
          exact hP hPj
      · refine Or.inr ⟨h1, j₀, by omega, hb, hPj, hm, fun j hj hPj' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact hmin j hj hPj'
        · rw [hj] at hPj'
          exact absurd hPj' hP
  have pre : ∀ σ, (∃ τ, ScanInv F P R k τ ∧ σ = τ.write 1 94 k) → G σ := by
    rintro σ ⟨τ, h, rfl⟩
    exact ⟨h.write_var hF.v94 (by decide) (by decide) (by decide) _, write_var_self _ _ _⟩
  refine (s1.seq (s2.seq s3)).mono pre (fun _ h => h) ?_
  simp only [Term.toExpression_var, Expression.length]
  omega

theorem triple_scan {F : State → Prop} {P : (Fin d → ℤ) → Prop} {R T : ℕ} {test : Command}
    (hF : ScanFrame F) (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (hR : ∀ σ, F σ → σ.arrays 1 90 = R) (hN : ∀ σ, F σ → σ.arrays 1 95 = ((2 * R + 1) ^ d : ℕ))
    (htest : ∀ w ∈ box R, Triple Q base test (fun σ => F σ ∧ Slot d 9 w σ)
      (fun σ => F σ ∧ Slot d 9 w σ ∧ IsFlag (σ.arrays 1 96) (P w)) T)
    (hs : TestSafe test) (hRQ : 2 * R + 1 ≤ Q) (hdQ : d < Q) :
    Triple Q base (scanCommand test) F
      (fun σ => F σ ∧ ScanResult P R (σ.arrays 1 91) (σ.arrays 1 92) (σ.arrays 1 93))
      (100 + (2 * R + 1) ^ d * (T + 800 + d * 1400)) := by
  have h1 : Triple Q base (.seq (.assign 91 0) (.seq (.assign 92 0) (.assign 93 0))) F
      (ScanInv F P R 0) 24 := by
    intro σ hσ
    refine ⟨⟨hF.v93 _ _ (hF.v92 _ _ (hF.v91 _ _ hσ)), Or.inl ⟨?_, fun j hj =>
      absurd hj (Nat.not_lt_zero j)⟩⟩, by simp [Command.cost,
        Expression.length]⟩
    simp only [Command.exec_seq, Command.exec_assign, Term.val_ofNat, Nat.cast_zero]
    rw [write_var_ne (by decide), write_var_ne (by decide), write_var_self]
  have h2 := Triple.loop (Q := Q) (base := base) (k := 94) (e := .var 95)
    (N := (2 * R + 1) ^ d) (b := scanBody test) (T := T + 700 + d * 1400)
    (P := ScanInv F P R 0) (I := ScanInv F P R)
    (fun σ h => by rw [Term.val_var, hN σ h.1, Int.toNat_natCast]) (fun σ h => h)
    fun k _ => triple_scanBody hF hd hR htest hs hRQ hdQ
  refine (h1.seq h2).mono (fun _ h => h) (fun σ h => ⟨h.1, scanResult_of_vals h.2⟩) ?_
  have := Nat.mul_le_mul_left ((2 * R + 1) ^ d)
    (show 47 + (T + 700 + d * 1400) ≤ T + 800 + d * 1400 by omega)
  simp only [Term.toExpression_var, Expression.length]
  omega

end B0180.Ram
