module

public import B0180.Algorithm.LevelCount

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} {G : State → Prop}

def SavedList (a s c : ℕ) (f0 : ℕ → Cut d) (P : Cut d → Prop) (σ : State) : Prop :=
  ∃ (f : ℕ → Cut d) (top : ℕ), CutRows a top f σ ∧ σ.arrays 1 151 = top ∧ s ≤ top ∧
    top ≤ s + c ∧ (∀ u < s, f u = f0 u) ∧ ∀ e, (∃ u, s ≤ u ∧ u < top ∧ f u = e) ↔ P e

theorem varStable_savedList {a s c k : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop}
    (hk : k ≠ 151) : VarStable (SavedList a s c f0 P) k := by
  rintro σ v ⟨f, top, h1, h2, h3, h4, h5, h6⟩
  exact ⟨f, top, cutRows_write_var h1 k v, (write_var_ne (Ne.symm hk) _).trans h2, h3, h4, h5,
    h6⟩

theorem arrayStable_savedList {a b s c : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop}
    (hb : b ≠ a) : ArrayStable (SavedList a s c f0 P) b := by
  rintro σ i v ⟨f, top, h1, h2, h3, h4, h5, h6⟩
  refine ⟨f, top, cutRows_write_other h1 hb i v, ?_, h3, h4, h5, h6⟩
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h2

theorem triple_saveList {a s c : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop} (hG : VarStable G 151) :
    Triple Q base (.assign 151 (.var 150)) (fun σ => G σ ∧ CutList a s c f0 P σ)
      (fun σ => (G σ ∧ SavedList a s c f0 P σ) ∧ σ.arrays 1 150 = σ.arrays 1 151) 20 := by
  refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
    (by simp [Expression.length])
  obtain ⟨hg, f, top, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨hG σ _ hg, f, top, cutRows_write_var h1 _ _, ?_, h3, h4, h5, h6⟩, ?_⟩
  · rw [write_var_self, Term.val_var]
    exact h2
  · rw [write_var_self, Term.val_var, write_var_ne (by decide)]

theorem triple_restoreList {a s c : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop} (hG : VarStable G 150) :
    Triple Q base (.assign 150 (.var 151)) (fun σ => G σ ∧ SavedList a s c f0 P σ)
      (fun σ => G σ ∧ CutList a s c f0 P σ) 20 := by
  refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
    (by simp [Expression.length])
  obtain ⟨hg, f, top, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨hG σ _ hg, f, top, cutRows_write_var h1 _ _, ?_, h3, h4, h5, h6⟩
  rw [write_var_self, Term.val_var]
  exact h2

def copyRow : Command :=
  .seq (.assign 170 (.var 152 + .var 193))
    (.seq (loadCut 51) (appendCut 50 52 (.var 156) (.var 157)))

def copyLoop : Command := .loop 193 (.var 153 - .var 152) copyRow

structure CopyInput (p0 p1 : ℕ) (fW : ℕ → Cut d) (Q base : ℕ) (G : State → Prop) : Prop where
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  first : ∀ σ, G σ → σ.arrays 1 152 = p0
  last : ∀ σ, G σ → σ.arrays 1 153 = p1
  rows : ∀ σ, G σ → CutRows 51 p1 fW σ
  vars : ∀ k, k = 70 ∨ k = 150 ∨ k = 156 ∨ k = 157 ∨ k = 170 ∨ k = 193 → VarStable G k
  arrays : ∀ b, b = 50 ∨ b = 52 → ArrayStable G b

def copyCost (d N : ℕ) := 100 + N * (1100 + d * 400)

theorem triple_copyLoop {p0 p1 s c : ℕ} {fW f0 : ℕ → Cut d} {P : Cut d → Prop}
    (hf : CopyInput p0 p1 fW Q base G) (hp : p0 ≤ p1) (hdQ : d < Q)
    (hQ : (p1 + 1) * (d + 2) < Q) (hcap : (s + c + (p1 - p0) + 1) * (d + 2) ≤ Q) :
    Triple Q base copyLoop (fun σ => G σ ∧ CutList 50 s c f0 P σ)
      (fun σ => G σ ∧ CutList 50 s (c + (p1 - p0)) f0
        (fun e => P e ∨ ∃ u, p0 ≤ u ∧ u < p1 ∧ fW u = e) σ) (copyCost d (p1 - p0)) := by
  have hp1Q : p1 + 1 ≤ Q := by
    have := Nat.le_mul_of_pos_right (p1 + 1) (show 0 < d + 2 by omega)
    omega
  let I := fun j σ => G σ ∧ CutList 50 s (c + j) f0
    (fun e => P e ∨ ∃ u, p0 ≤ u ∧ u < p0 + j ∧ fW u = e) σ
  have step : ∀ j < p1 - p0, Triple Q base copyRow (fun σ => I j σ ∧ σ.arrays 1 193 = j)
      (I (j + 1)) (1050 + d * 400) := by
    intro j hj
    let e := fW (p0 + j)
    let G1 := fun σ => (G σ ∧ σ.arrays 1 193 = j) ∧ σ.arrays 1 170 = ((p0 + j : ℕ) : ℤ)
    let Pj := fun e' => P e' ∨ ∃ u, p0 ≤ u ∧ u < p0 + j ∧ fW u = e'
    have a1 : Triple Q base (.assign 170 (.var 152 + .var 193))
        (fun σ => I j σ ∧ σ.arrays 1 193 = j)
        (fun σ => G1 σ ∧ CutList 50 s (c + j) f0 Pj σ) 60 := by
      refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
        (by simp [Expression.length])
      refine ⟨⟨⟨hf.vars 170 (by omega) σ _ h.1.1, (write_var_ne (by decide) _).trans h.2⟩, ?_⟩,
        h.1.2.write_var (by decide) _⟩
      rw [write_var_self, Term.val_add_nat (Term.val_var_nat (hf.first σ h.1.1))
        (Term.val_var_nat h.2) (by omega)]
    have v1 : ∀ k, k = 70 ∨ k = 156 ∨ k = 157 → VarStable (fun σ => G1 σ ∧
        CutList 50 s (c + j) f0 Pj σ) k := fun k hk =>
      ((((hf.vars k (by omega)).and (varStable_var (by omega) _)).and
        (varStable_var (by omega) _))).and (varStable_cutList (by omega))
    have ld := triple_loadCut (Q := Q) (base := base)
      (G := fun σ => G1 σ ∧ CutList 50 s (c + j) f0 Pj σ) (a := 51) (u := p0 + j) (e := e)
      (v1 70 (by omega)) (v1 156 (by omega)) (v1 157 (by omega))
      ((((hf.arrays 52 (by omega)).and (arrayStable_var _ _ _)).and
        (arrayStable_var _ _ _)).and (arrayStable_cutList (by decide)))
      (fun σ h => hf.dim σ h.1.1.1) (fun σ h => h.1.2)
      (fun σ h => hf.rows σ h.1.1.1 (p0 + j) (by omega))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hQ)
    let G2 := fun σ => ((G1 σ ∧ Slot d 52 e.1 σ) ∧ σ.arrays 1 156 = (e.2.1.1 : ℤ)) ∧
      σ.arrays 1 157 = e.2.2
    have g70 : VarStable G2 70 := fun σ v h => ⟨⟨⟨⟨⟨hf.vars 70 (by omega) σ v h.1.1.1.1.1,
      (write_var_ne (by decide) _).trans h.1.1.1.1.2⟩, (write_var_ne (by decide) _).trans
      h.1.1.1.2⟩, varStable_slot _ _ _ σ v h.1.1.2⟩, (write_var_ne (by decide) _).trans h.1.2⟩,
      (write_var_ne (by decide) _).trans h.2⟩
    have g150 : VarStable G2 150 := fun σ v h => ⟨⟨⟨⟨⟨hf.vars 150 (by omega) σ v h.1.1.1.1.1,
      (write_var_ne (by decide) _).trans h.1.1.1.1.2⟩, (write_var_ne (by decide) _).trans
      h.1.1.1.2⟩, varStable_slot _ _ _ σ v h.1.1.2⟩, (write_var_ne (by decide) _).trans h.1.2⟩,
      (write_var_ne (by decide) _).trans h.2⟩
    have g50 : ArrayStable G2 50 := fun σ i v h => ⟨⟨⟨⟨⟨hf.arrays 50 (by omega) σ i v
      h.1.1.1.1.1, arrayStable_var _ _ _ σ i v h.1.1.1.1.2⟩, arrayStable_var _ _ _ σ i v
      h.1.1.1.2⟩, arrayStable_slot (by decide) _ σ i v h.1.1.2⟩, arrayStable_var _ _ _ σ i v
      h.1.2⟩, arrayStable_var _ _ _ σ i v h.2⟩
    have ap := triple_appendList (Q := Q) (base := base) (G := G2) (a := 50) (b := 52) (s := s)
      (c := c + j) (f0 := f0) (P := Pj) (w := e.1) (qv := e.2.1) (cv := e.2.2) (q := .var 156)
      (thr := .var 157) g70 g150 g50 (fun σ h => hf.dim σ h.1.1.1.1.1) (fun σ h => h.1.1.2)
      (fun σ h => h.1.2) (fun σ h => h.2) hdQ
      (le_trans (Nat.mul_le_mul_right _ (by omega)) hcap)
    have ld' := ld.mono (R' := fun σ => G2 σ ∧ CutList 50 s (c + j) f0 Pj σ) (fun _ h => h)
      (fun σ h => ⟨⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩, h.1.1.1.2⟩) le_rfl
    refine (a1.seq (ld'.seq ap)).mono (fun _ h => h) (fun σ h => ⟨h.1.1.1.1.1.1,
      h.2.mono (by omega) fun e' => ?_⟩) ?_
    · constructor
      · rintro ((h' | ⟨u, h1, h2, h3⟩) | h')
        · exact Or.inl h'
        · exact Or.inr ⟨u, h1, by omega, h3⟩
        · exact Or.inr ⟨p0 + j, by omega, by omega, h'.symm⟩
      · rintro (h' | ⟨u, h1, h2, h3⟩)
        · exact Or.inl (Or.inl h')
        · rcases Nat.lt_succ_iff_lt_or_eq.1 (show u < p0 + j + 1 by omega) with h2 | h2
          · exact Or.inl (Or.inr ⟨u, h1, h2, h3⟩)
          · subst h2
            exact Or.inr h3.symm
    · simp only [Term.toExpression_var, Expression.length]
      omega
  have lp := Triple.loop_var (Q := Q) (base := base) (k := 193) (e := .var 153 - .var 152)
    (N := p1 - p0) (b := copyRow) (T := 1050 + d * 400)
    (P := fun σ => G σ ∧ CutList 50 s c f0 P σ) (I := I)
    (fun σ h => by rw [Term.val_sub_nat (Term.val_var_nat (hf.last σ h.1))
      (Term.val_var_nat (hf.first σ h.1)) hp (by nlinarith), Int.toNat_natCast])
    (fun σ h => ⟨h.1, h.2.mono (by omega) fun e => ⟨fun h' => Or.inl h', fun h' => h'.elim id
      fun ⟨u, h1, h2, _⟩ => absurd h2 (by omega)⟩⟩)
    (fun j _ => (hf.vars 193 (by omega)).and (varStable_cutList (by decide))) step
  refine lp.mono (fun _ h => h) (fun σ h => ⟨h.1, h.2.mono le_rfl fun e => by
    rw [show p0 + (p1 - p0) = p1 by omega]⟩) ?_
  simp only [copyCost, Term.toExpression_sub, Term.toExpression_var, Expression.length,
    length_wrapExpression]
  have := Nat.mul_le_mul_left (p1 - p0) (show 47 + (1050 + d * 400) ≤ 1100 + d * 400 by omega)
  omega

end B0180.Ram
