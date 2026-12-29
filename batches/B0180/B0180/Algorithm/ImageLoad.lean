module

public import B0180.Algorithm.ImageData

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d]

theorem Triple.assign_when {P : State → Prop} {k : ℕ} {e : Term} {v : ℤ} {C : Prop}
    (hP : VarStable P k) (he : ∀ σ, P σ → C → e.val Q base σ = v) :
    Triple Q base (.assign k e) P (fun σ => P σ ∧ (C → σ.arrays 1 k = v))
      (e.toExpression.length + 7) :=
  Triple.assign fun σ h => ⟨hP σ _ h, fun hc => by rw [write_var_self, he σ h hc]⟩

def levelTerm (c : ℕ) : Term := .get 40 (8 * .var 132 + .lit c)

def loadLevel : Command :=
  .seq (.seq (.seq (.assign 132 (.var 140 - .var 131)) (.assign 141 (levelTerm 0)))
      (.seq (.assign 142 (levelTerm 1)) (.assign 144 (levelTerm 2))))
    (.seq (.seq (.assign 145 (levelTerm 3)) (.assign 146 (levelTerm 4)))
      (.seq (.assign 103 (levelTerm 5)) (.assign 106 (levelTerm 6))))

structure Loaded (G : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (B st ln i : ℕ)
    (σ : State) : Prop where
  base : G σ
  level : σ.arrays 1 132 = i
  start : σ.arrays 1 141 = st
  count : σ.arrays 1 142 = ln
  length : 0 < i → σ.arrays 1 144 = cl Λ (i - 1)
  top : 0 < i → σ.arrays 1 145 = ((tau (i - 1) * cl Λ (i - 1) : ℕ) : ℤ)
  pivot : 0 < i → σ.arrays 1 146 = (pv (cv Λ) (i - 1)).1
  offset : σ.arrays 1 103 = tableOffset d B i
  radius : σ.arrays 1 106 = reductionRadius d B i

def LoadedVar (k : ℕ) : Prop :=
  k ≠ 132 ∧ k ≠ 141 ∧ k ≠ 142 ∧ k ≠ 144 ∧ k ≠ 145 ∧ k ≠ 146 ∧ k ≠ 103 ∧ k ≠ 106

theorem loaded_var {G : State → Prop} {Λ : AddSubgroup (Fin d → ℤ)} {B st ln i k : ℕ}
    (hG : VarStable G k) (hk : LoadedVar k) : VarStable (Loaded G Λ B st ln i) k := by
  intro σ v h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
  exact ⟨hG σ v h.base, (write_var_ne (Ne.symm h1) _).trans h.level,
    (write_var_ne (Ne.symm h2) _).trans h.start, (write_var_ne (Ne.symm h3) _).trans h.count,
    fun hi => (write_var_ne (Ne.symm h4) _).trans (h.length hi),
    fun hi => (write_var_ne (Ne.symm h5) _).trans (h.top hi),
    fun hi => (write_var_ne (Ne.symm h6) _).trans (h.pivot hi),
    (write_var_ne (Ne.symm h7) _).trans h.offset, (write_var_ne (Ne.symm h8) _).trans h.radius⟩

theorem loaded_array {G : State → Prop} {Λ : AddSubgroup (Fin d → ℤ)} {B st ln i b : ℕ}
    (hG : ArrayStable G b) : ArrayStable (Loaded G Λ B st ln i) b := by
  intro σ m v h
  have e : ∀ k, (σ.write (b + 2) m v).arrays 1 k = σ.arrays 1 k := fun k => by
    rw [State.write_arrays, ite_eq_right (by omega)]
  exact ⟨hG σ m v h.base, (e _).trans h.level, (e _).trans h.start, (e _).trans h.count,
    fun hi => (e _).trans (h.length hi), fun hi => (e _).trans (h.top hi),
    fun hi => (e _).trans (h.pivot hi), (e _).trans h.offset, (e _).trans h.radius⟩

theorem varStable_when {k k' : ℕ} (hk : k ≠ k') (C : Prop) (v : ℤ) :
    VarStable (fun σ => C → σ.arrays 1 k' = v) k :=
  fun _ v' h hc => (write_var_ne (Ne.symm hk) v').trans (h hc)

def IsLoadVar (k : ℕ) : Prop :=
  k = 132 ∨ k = 141 ∨ k = 142 ∨ k = 144 ∨ k = 145 ∨ k = 146 ∨ k = 103 ∨ k = 106

theorem triple_loadLevel {G : State → Prop} {Λ : AddSubgroup (Fin d → ℤ)} {l B u : ℕ}
    {st ln : ℕ → ℕ} {recs : ℕ → ℕ → Fin d × ℤ × ℤ}
    (hT : ∀ σ, G σ → ImageTables Λ l B st ln recs σ)
    (h131 : ∀ σ, G σ → σ.arrays 1 131 = u) (hu : u ≤ l) (hQ : 8 * l + 8 ≤ Q)
    (hv : ∀ k, IsLoadVar k → VarStable G k) :
    Triple Q base loadLevel G (Loaded G Λ B (st (l - u)) (ln (l - u)) (l - u)) 1000 := by
  let i := l - u
  have hi : i ≤ l := Nat.sub_le l u
  have rdl : ∀ σ, σ.arrays 1 132 = (i : ℤ) → ∀ c, c ≤ 7 →
      (levelTerm c).val Q base σ = σ.arrays 42 (8 * i + c) := by
    intro σ h c hc
    have e1 := Term.val_mul_nat (Term.val_ofNat (Q := Q) (base := base) (σ := σ) 8)
      (Term.val_var_nat h) (show 8 * i ≤ Q by omega)
    have e2 := Term.val_add_nat e1 (Term.val_lit (Q := Q) (base := base) (σ := σ) (c : ℤ))
      (show 8 * i + c ≤ Q by omega)
    exact Term.val_get_nat 40 e2 (by omega)
  have ent : ∀ σ, G σ → LevelEntry Λ B (st i) (ln i) i σ := fun σ h => (hT σ h).entries i hi
  let P1 := fun σ => G σ ∧ (True → σ.arrays 1 132 = (i : ℤ))
  have s1 : Triple Q base (.assign 132 (.var 140 - .var 131)) G P1 _ :=
    Triple.assign_when (hv 132 (by unfold IsLoadVar; omega)) fun σ h _ =>
      Term.val_sub_nat (Term.val_var_nat ((hT σ h).level)) (Term.val_var_nat (h131 σ h)) hu
        (by omega)
  have g1 : ∀ σ, P1 σ → σ.arrays 1 132 = (i : ℤ) := fun σ h => h.2 trivial
  have st1 : ∀ k, IsLoadVar k → k ≠ 132 → VarStable P1 k :=
    fun k hk h1 => (hv k hk).and (varStable_when h1 _ _)
  let P2 := fun σ => P1 σ ∧ (True → σ.arrays 1 141 = (st i : ℤ))
  have s2 : Triple Q base (.assign 141 (levelTerm 0)) P1 P2 _ :=
    Triple.assign_when (st1 141 (by unfold IsLoadVar; omega) (by decide))
      fun σ h _ => (rdl σ (g1 σ h) 0 (by omega)).trans (ent σ h.1).1
  have st2 : ∀ k, IsLoadVar k → k ≠ 132 → k ≠ 141 → VarStable P2 k :=
    fun k hk h1 h2 => (st1 k hk h1).and (varStable_when h2 _ _)
  let P3 := fun σ => P2 σ ∧ (True → σ.arrays 1 142 = (ln i : ℤ))
  have s3 : Triple Q base (.assign 142 (levelTerm 1)) P2 P3 _ :=
    Triple.assign_when (st2 142 (by unfold IsLoadVar; omega) (by decide) (by decide))
      fun σ h _ => (rdl σ (g1 σ h.1) 1 (by omega)).trans (ent σ h.1.1).2.1
  have st3 : ∀ k, IsLoadVar k → k ≠ 132 → k ≠ 141 → k ≠ 142 → VarStable P3 k :=
    fun k hk h1 h2 h3 => (st2 k hk h1 h2).and (varStable_when h3 _ _)
  let P4 := fun σ => P3 σ ∧ (0 < i → σ.arrays 1 144 = (cl Λ (i - 1) : ℤ))
  have s4 : Triple Q base (.assign 144 (levelTerm 2)) P3 P4 _ :=
    Triple.assign_when (st3 144 (by unfold IsLoadVar; omega) (by decide) (by decide) (by decide))
      fun σ h hp => (rdl σ (g1 σ h.1.1) 2 (by omega)).trans ((ent σ h.1.1.1).2.2.1 hp).1
  have st4 : ∀ k, IsLoadVar k → k ≠ 132 → k ≠ 141 → k ≠ 142 → k ≠ 144 → VarStable P4 k :=
    fun k hk h1 h2 h3 h4 => (st3 k hk h1 h2 h3).and (varStable_when h4 _ _)
  let P5 := fun σ => P4 σ ∧ (0 < i → σ.arrays 1 145 = ((tau (i - 1) * cl Λ (i - 1) : ℕ) : ℤ))
  have s5 : Triple Q base (.assign 145 (levelTerm 3)) P4 P5 _ :=
    Triple.assign_when (st4 145 (by unfold IsLoadVar; omega) (by decide) (by decide) (by decide)
      (by decide))
      fun σ h hp => (rdl σ (g1 σ h.1.1.1) 3 (by omega)).trans ((ent σ h.1.1.1.1).2.2.1 hp).2.1
  have st5 : ∀ k, IsLoadVar k → k ≠ 132 → k ≠ 141 → k ≠ 142 → k ≠ 144 → k ≠ 145 →
      VarStable P5 k :=
    fun k hk h1 h2 h3 h4 h5 => (st4 k hk h1 h2 h3 h4).and (varStable_when h5 _ _)
  let P6 := fun σ => P5 σ ∧ (0 < i → σ.arrays 1 146 = ((pv (cv Λ) (i - 1)).1 : ℤ))
  have s6 : Triple Q base (.assign 146 (levelTerm 4)) P5 P6 _ :=
    Triple.assign_when (st5 146 (by unfold IsLoadVar; omega) (by decide) (by decide) (by decide)
      (by decide) (by decide))
      fun σ h hp => (rdl σ (g1 σ h.1.1.1.1) 4 (by omega)).trans
        ((ent σ h.1.1.1.1.1).2.2.1 hp).2.2
  have st6 : ∀ k, IsLoadVar k → k ≠ 132 → k ≠ 141 → k ≠ 142 → k ≠ 144 → k ≠ 145 → k ≠ 146 →
      VarStable P6 k :=
    fun k hk h1 h2 h3 h4 h5 h6 => (st5 k hk h1 h2 h3 h4 h5).and (varStable_when h6 _ _)
  let P7 := fun σ => P6 σ ∧ (True → σ.arrays 1 103 = (tableOffset d B i : ℤ))
  have s7 : Triple Q base (.assign 103 (levelTerm 5)) P6 P7 _ :=
    Triple.assign_when (st6 103 (by unfold IsLoadVar; omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
      fun σ h _ => (rdl σ (g1 σ h.1.1.1.1.1) 5 (by omega)).trans
        (ent σ h.1.1.1.1.1.1).2.2.2.1
  have st7 : VarStable P7 106 :=
    (st6 106 (by unfold IsLoadVar; omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).and (varStable_when (by decide) _ _)
  let P8 := fun σ => P7 σ ∧ (True → σ.arrays 1 106 = (reductionRadius d B i : ℤ))
  have s8 : Triple Q base (.assign 106 (levelTerm 6)) P7 P8 _ :=
    Triple.assign_when st7
      fun σ h _ => (rdl σ (g1 σ h.1.1.1.1.1.1) 6 (by omega)).trans
        (ent σ h.1.1.1.1.1.1.1).2.2.2.2
  refine ((((s1.seq s2).seq (s3.seq s4)).seq ((s5.seq s6).seq (s7.seq s8)))).mono (fun _ h => h)
    (fun σ h => ?_) ?_
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨h0, h1 trivial, h2 trivial, h3 trivial, h4, h5, h6, h7 trivial, h8 trivial⟩
  · decide

end B0180.Ram
