module

public import B0180.Algorithm.HeightSetup

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {Λ : AddSubgroup (Fin d → ℤ)} {x : Fin n} {i R : ℕ} {F : State → Prop}

theorem HeightInput.readyVar (hf : HeightInput s Λ x i F) {k : ℕ}
    (h1 : 51 ≤ k) (h2 : k ≤ 97) (h3 : k ≠ 80) (h4 : k ≠ 87) (h5 : k ≠ 88)
    (h6 : k ≠ 90) (h7 : k ≠ 95) : VarStable (HeightReady F Λ i R) k :=
  (((hf.vars k h1 (by omega) h3 h4 h5).and (varStable_var h6 _)).and
    (varStable_var h7 _)).and (varStable_var (by omega) _)

theorem HeightInput.readyArray (hf : HeightInput s Λ x i F) {a : ℕ}
    (h1 : 9 ≤ a) (h2 : a ≤ 11) : ArrayStable (HeightReady F Λ i R) a :=
  (((hf.arrays a h1 h2).and (arrayStable_var _ _ _)).and
    (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)

theorem HeightInput.readyScan (hf : HeightInput s Λ x i F) :
    ScanFrame (HeightReady F Λ i R) := by
  constructor
  all_goals first | apply hf.readyVar | apply hf.readyArray
  all_goals decide

theorem HeightInput.readyTest (hf : HeightInput s Λ x i F) :
    HeightFrame s Λ x i (HeightReady F Λ i R) := by
  refine ⟨?_, fun σ h => (hf.tables σ h.1.1.1).2.1, fun σ h => (hf.tables σ h.1.1.1).2.2,
    fun _ h => h.2⟩
  constructor
  · exact fun σ h => hf.base σ h.1.1.1
  · exact fun σ h => hf.center σ h.1.1.1
  · exact fun σ h => hf.index σ h.1.1.1
  · exact fun σ h m hm => (hf.tables σ h.1.1.1).2.1 m (by omega)
  · exact fun σ h m hm => (hf.tables σ h.1.1.1).2.2 m (by omega)
  all_goals first | apply hf.readyVar | apply hf.readyArray
  all_goals decide

def heightLevel := Command.seq heightSetup heightSearch

def HeightResult (F : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (σ : State) : Prop :=
  ((F σ ∧ σ.arrays 1 98 = elimDen (cv Λ) i) ∧ σ.arrays 1 97 = heightNum Λ i) ∧
    Slot d 9 (hv Λ i) σ

theorem triple_heightLevel (hf : HeightInput s Λ x i F) (hb : Sizes d n Q base)
    (ho : Out Λ (Wc Λ i)) (hr : R = heightRadius Λ i) (h4 : 4 ≤ Q)
    (hm : ∀ w ∈ box R, (w ∈ Λ ↔ orbitMap s x w = x))
    (hdQ : d * d + d < Q) (hR : 2 * R + 1 ≤ Q) (hN : (2 * R + 1) ^ d ≤ Q)
    (hB : 2 * (elimBound R i * elimBound R i) ≤ Q) :
    Triple Q base heightLevel F (HeightResult F Λ i)
      (500 + d * 1100 + heightSearchCost d R) := by
  have setup := triple_heightSetup hf hb ho hr hdQ hR hN hB
  have scan := triple_heightSearch hf.readyScan (by apply hf.readyVar <;> decide)
    hf.readyTest hb ho hr h4 (fun _ h => h.1.1.2) (fun _ h => h.1.2) hm hR hdQ hB
  exact (setup.seq scan).mono (fun _ h => h)
    (fun _ h => ⟨⟨⟨h.1.1.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩) le_rfl

def Entries (a : ℕ) (f : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∀ m < i, σ.arrays (a + 2) m = f m

theorem varStable_entries (a k : ℕ) (f : ℕ → ℤ) (i : ℕ) : VarStable (Entries a f i) k :=
  fun σ v h m hm => by
    rw [State.write_arrays, ite_eq_right (by omega)]
    exact h m hm

theorem arrayStable_entries {a b : ℕ} (hne : a ≠ b) (f : ℕ → ℤ) (i : ℕ) :
    ArrayStable (Entries a f i) b := fun σ j v h m hm => by
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h m hm

theorem triple_entry {a k : ℕ} {f : ℕ → ℤ} (ha : ArrayStable F a)
    (hi : ∀ σ, F σ → σ.arrays 1 80 = i) (hv : ∀ σ, F σ → σ.arrays 1 k = f i)
    (hiQ : i < Q) :
    Triple Q base (.put a (.var 80) (.var k)) (fun σ => F σ ∧ Entries a f i σ)
      (fun σ => F σ ∧ Entries a f (i + 1) σ) 30 := by
  refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
    (by simp [Expression.length])
  rw [Term.val_var, hi σ h.1, emod_nat hiQ, Term.val_var, hv σ h.1]
  refine ⟨ha σ _ _ h.1, fun m hm => ?_⟩
  rw [State.write_arrays]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
  · rw [ite_eq_right (by omega)]
    exact h.2 m hm
  · exact ite_eq_left ⟨rfl, rfl⟩

def HeightTables (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (σ : State) : Prop :=
  RowsTable d 15 (hv Λ) i σ ∧ Entries 16 (heightNum Λ) i σ ∧ Entries 17 (elimDen (cv Λ)) i σ

theorem varStable_heights (Λ : AddSubgroup (Fin d → ℤ)) (i k : ℕ) :
    VarStable (HeightTables Λ i) k :=
  (varStable_rows _ _ _ _).and ((varStable_entries _ _ _ _).and (varStable_entries _ _ _ _))

theorem arrayStable_heights {a : ℕ} (ha : a < 15) (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) :
    ArrayStable (HeightTables Λ i) a :=
  (arrayStable_rows (by omega) _ _).and ((arrayStable_entries (by omega) _ _).and
    (arrayStable_entries (by omega) _ _))

def saveHeight : Command :=
  .seq (.seq (storeRow 15 9) (.put 16 (.var 80) (.var 97))) (.put 17 (.var 80) (.var 98))

theorem triple_saveHeight (h70 : VarStable F 70)
    (ha : ∀ j, 15 ≤ j → j ≤ 17 → ArrayStable F j)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (hi : ∀ σ, F σ → σ.arrays 1 80 = i) (hid : i < d) (hdQ : d * d + d < Q) :
    Triple Q base saveHeight (HeightResult (fun σ => F σ ∧ HeightTables Λ i σ) Λ i)
      (fun σ => F σ ∧ HeightTables Λ (i + 1) σ) (160 + d * 200) := by
  let G := HeightResult F Λ i
  have g70 : VarStable G 70 :=
    ((h70.and (varStable_var (by decide) _)).and
      (varStable_var (by decide) _)).and (varStable_slot _ _ _)
  have ga : ∀ a, 15 ≤ a → a ≤ 17 → ArrayStable G a := fun a h1 h2 =>
    (((ha a h1 h2).and (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)).and
      (arrayStable_slot (by omega) _)
  let A := RowsTable d 15 (hv Λ)
  let B := Entries 16 (heightNum Λ)
  let C := Entries 17 (elimDen (cv Λ))
  let J := fun σ => (G σ ∧ C i σ) ∧ B i σ
  have j70 : VarStable J 70 :=
    (g70.and (varStable_entries _ _ _ _)).and (varStable_entries _ _ _ _)
  have j15 : ArrayStable J 15 :=
    ((ga 15 (by decide) (by decide)).and (arrayStable_entries (by decide) _ _)).and
      (arrayStable_entries (by decide) _ _)
  have row := triple_storeRow (a := 9) (j := 15) (v := hv Λ) j70 j15
    (fun σ h => hd σ h.1.1.1.1.1) (fun σ h => hi σ h.1.1.1.1.1)
    (fun _ h => h.1.1.2) hid hdQ
  let K := fun σ => (G σ ∧ C i σ) ∧ A (i + 1) σ
  have k16 : ArrayStable K 16 :=
    ((ga 16 (by decide) (by decide)).and (arrayStable_entries (by decide) _ _)).and
      (arrayStable_rows (by decide) _ _)
  have num := triple_entry (base := base) (f := heightNum Λ) (k := 97) k16
    (fun σ h => hi σ h.1.1.1.1.1) (fun _ h => h.1.1.1.2) (show i < Q by omega)
  let L := fun σ => (G σ ∧ A (i + 1) σ) ∧ B (i + 1) σ
  have l17 : ArrayStable L 17 :=
    ((ga 17 (by decide) (by decide)).and (arrayStable_rows (by decide) _ _)).and
      (arrayStable_entries (by decide) _ _)
  have den := triple_entry (base := base) (f := elimDen (cv Λ)) (k := 98) l17
    (fun σ h => hi σ h.1.1.1.1.1) (fun _ h => h.1.1.1.1.2) (show i < Q by omega)
  have rn := row.seq (num.mono (fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun _ h => h) le_rfl)
  have all := rn.seq (den.mono (fun _ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.1.2⟩)
    (fun _ h => h) le_rfl)
  refine all.mono (fun σ h => ?_)
    (fun _ h => ⟨h.1.1.1.1.1.1, h.1.1.2, h.1.2, h.2⟩) (by omega)
  obtain ⟨⟨⟨⟨hf, hr, hn, hd'⟩, he⟩, hm⟩, hs⟩ := h
  exact ⟨⟨⟨⟨⟨⟨hf, he⟩, hm⟩, hs⟩, hd'⟩, hn⟩, hr⟩

end B0180.Ram
