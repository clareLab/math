module

public import B0180.Algorithm.RegionLoop

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base r B : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n} {F : State → Prop} {σ : State}

structure RegionInput (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r B : ℕ)
    (F : State → Prop) : Prop extends CenterSetup s x r B F where
  constant : ∀ σ, F σ → σ.arrays 1 33 = c0B d
  extraVars : ∀ k, 118 ≤ k → k ≤ 120 → VarStable F k
  extraArrays : ∀ a, 24 ≤ a → a ≤ 27 → ArrayStable F a

theorem CenterTables.lattice (h : CenterTables s x r B F σ) : LatticeData s x r F σ :=
  h.1.1.1.1

theorem CenterTables.original (h : CenterTables s x r B F σ) : F σ := h.lattice.1.1.1.1

theorem CenterTables.active (h : CenterTables s x r B F σ) :
    σ.arrays 1 88 = levC s x r := h.lattice.1.1.1.2

theorem CenterTables.ys (h : CenterTables s x r B F σ) :
    YTable (cv (latC s x r)) (levC s x r) σ :=
  fun m hm => h.lattice.1.2.2.1 m (hm.trans_le (lev_mono _ (by omega : r ≤ 2 * r)))

theorem CenterTables.ps (h : CenterTables s x r B F σ) :
    PivotTable (cv (latC s x r)) (levC s x r) σ :=
  fun m hm => h.lattice.1.2.2.2 m (hm.trans_le (lev_mono _ (by omega : r ≤ 2 * r)))

theorem CenterTables.activeTable (h : CenterTables s x r B F σ) :
    VectorTable 23 (tableOffset d B (levC s x r)) (reductionRadius d B (levC s x r))
      (redS (latC s x r) (levC s x r)) σ :=
  h.2 _ (Nat.lt_succ_of_le (lev_mono _ (by omega : r ≤ 2 * r)))

theorem centerTables_var (hf : RegionInput s x r B F) {k : ℕ}
    (hk : 51 ≤ k ∧ k ≤ 120 ∧ k ≠ 88 ∧ k ≠ 100 ∧ (k < 112 ∨ 115 < k)) :
    VarStable (CenterTables s x r B F) k := by
  have v : VarStable F k := by
    by_cases h : k ≤ 100
    · exact hf.input.vars _ hk.1 h
    by_cases h' : k ≤ 117
    · exact hf.vars _ (by omega) h' (by omega)
    exact hf.extraVars _ (by omega) hk.2.1
  have g : VarStable (LatticeData s x r F) k :=
    (((v.and (varStable_var (by omega) _)).and (varStable_var (by omega) _)).and
      (varStable_tables _ _ _)).and (varStable_heights _ _ _)
  exact rowFrame_var (((g.and (varStable_var (by omega) _)).and
    (varStable_var (by omega) _)).and (varStable_var (by omega) _))

theorem centerTables_array (hf : RegionInput s x r B F) {a : ℕ}
    (ha : 9 ≤ a ∧ a ≤ 11 ∨ 18 ≤ a ∧ a ≤ 22 ∨ 24 ≤ a ∧ a ≤ 27) :
    ArrayStable (CenterTables s x r B F) a := by
  have v : ArrayStable F a := by
    rcases ha with h | h | h
    · exact hf.input.arrays _ h.1 (by omega)
    · exact hf.arrays _ h.1 (by omega)
    · exact hf.extraArrays _ h.1 h.2
  have g : ArrayStable (LatticeData s x r F) a :=
    ((((v.and (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)).and
      (arrayStable_tables _ _ (by omega) (by omega) (by omega))).and
      ((arrayStable_rows (by omega) _ _).and ((arrayStable_entries (by omega) _ _).and
        (arrayStable_entries (by omega) _ _))))
  exact rowFrame_array (((g.and (arrayStable_var _ _ _)).and
    (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)) (by omega)

def ActiveData (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r B : ℕ) (F : State → Prop)
    (σ : State) : Prop :=
  let l := levC s x r
  ((((CenterTables s x r B F σ ∧ σ.arrays 1 80 = l) ∧
    σ.arrays 1 103 = tableOffset d B l) ∧ σ.arrays 1 106 = reductionRadius d B l) ∧
    σ.arrays 1 118 = ((c0B d * r : ℕ) : ℤ)) ∧ σ.arrays 1 119 = ((2 * (c0B d * r) + 1) ^ d : ℕ)

def RegionReady (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r B : ℕ) (F : State → Prop)
    (σ : State) : Prop :=
  ActiveData s x r B F σ ∧ σ.arrays 1 98 = elimDen (cv (latC s x r)) (levC s x r)

theorem ActiveData.tables (h : ActiveData s x r B F σ) : CenterTables s x r B F σ :=
  h.1.1.1.1.1

theorem activeData_var (hf : RegionInput s x r B F) {k : ℕ}
    (hk : 51 ≤ k ∧ k ≤ 79 ∨ 81 ≤ k ∧ k ≤ 85 ∨ k = 98 ∨ k = 99 ∨ k = 101 ∨ k = 102 ∨ k = 120) :
    VarStable (ActiveData s x r B F) k :=
  (((((centerTables_var hf (k := k) (by omega)).and (varStable_var (by omega) _)).and
    (varStable_var (by omega) _)).and (varStable_var (by omega) _)).and
    (varStable_var (by omega) _)).and (varStable_var (by omega) _)

theorem regionReady_array (hf : RegionInput s x r B F) {a : ℕ}
    (ha : a = 9 ∨ a = 10 ∨ a = 21 ∨ 24 ≤ a ∧ a ≤ 27) :
    ArrayStable (RegionReady s x r B F) a :=
  ((((((centerTables_array hf (a := a) (by omega)).and (arrayStable_var _ _ _)).and
    (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)).and
    (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)

theorem regionReady_frame (hf : RegionInput s x r B F) :
    RegionFrame s x r B (RegionReady s x r B F) :=
  ⟨fun σ h => hf.input.base σ h.1.tables.original, fun σ h => hf.input.center σ h.1.tables.original,
    fun _ h => h.1.1.2, fun _ h => h.1.2, fun _ h => h.1.1.1.1.2, fun _ h => h.1.1.1.2,
    fun _ h => h.1.tables.activeTable, fun k hk =>
      (activeData_var hf (k := k) (by omega)).and (varStable_var (by omega) _),
    fun a ha => regionReady_array hf (by omega)⟩

theorem regionReady_projection (hf : RegionInput s x r B F) (hb : Sizes d n Q base) :
    ProjectionInput (cv (latC s x r)) (levC s x r) Q base (RegionReady s x r B F) :=
  ⟨fun σ h => val_inputDim (hf.input.base σ h.1.tables.original).1 hb,
    fun _ h => h.1.1.1.1.1.2, fun _ h => h.1.tables.ys, fun _ h => h.1.tables.ps,
    fun _ h => h.2, fun k hk =>
      (activeData_var hf (k := k) (by omega)).and (varStable_var (by omega) _),
    fun a ha => regionReady_array hf (by omega)⟩

end B0180.Ram
