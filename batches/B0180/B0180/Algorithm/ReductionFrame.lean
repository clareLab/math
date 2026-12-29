module

public import B0180.Algorithm.Generator

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d B Q base i L : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)} {F : State → Prop}

structure ReductionOuter (Λ : AddSubgroup (Fin d → ℤ)) (L B Q base : ℕ) (F : State → Prop) :
    Prop where
  dim : ∀ σ, F σ → inputDim.val Q base σ = d
  chain : ∀ σ, F σ → RowsTable d 12 (cv Λ) L σ
  gen : ∀ σ, F σ → RowsTable d 15 (hv Λ) L σ
  pivot : ∀ σ, F σ → PivotTable (cv Λ) L σ
  length : ∀ σ, F σ → σ.arrays 1 100 = L
  constant : ∀ σ, F σ → σ.arrays 1 112 = kX d 1
  factor : ∀ σ, F σ → σ.arrays 1 113 = reductionFactor d
  bound : ∀ σ, F σ → σ.arrays 1 114 = B
  stride : ∀ σ, F σ → σ.arrays 1 115 = rowCount d B 0
  vars : ∀ k, 70 ≤ k ∧ k ≤ 73 ∨ k = 80 ∨ 101 ≤ k ∧ k ≤ 111 ∨ k = 116 ∨ k = 117 →
    VarStable F k
  arrays : ∀ a, 18 ≤ a → a ≤ 23 → ArrayStable F a

def ReductionTables (Λ : AddSubgroup (Fin d → ℤ)) (B i : ℕ) (σ : State) : Prop :=
  ∀ m < i, VectorTable 23 (tableOffset d B m) (reductionRadius d B m) (redS Λ m) σ

def RowFrame (F : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (B i : ℕ) (σ : State) : Prop :=
  F σ ∧ ReductionTables Λ B i σ

theorem rowFrame_var {k : ℕ} (h : VarStable F k) : VarStable (RowFrame F Λ B i) k := by
  intro σ v hs
  exact ⟨h σ v hs.1, fun m hm => varStable_tableRows _ _ _ _ _ σ v (hs.2 m hm)⟩

theorem rowFrame_array {a : ℕ} (h : ArrayStable F a) (ha : a ≠ 23) :
    ArrayStable (RowFrame F Λ B i) a := by
  intro σ j v hs
  exact ⟨h σ j v hs.1, fun m hm => arrayStable_tableRows ha _ _ _ _ σ j v (hs.2 m hm)⟩

theorem rowFrame_table (h : ArrayStable F 23) :
    TableStable (RowFrame F Λ B i) d (tableOffset d B i) := by
  intro σ j t v hs
  refine ⟨h σ _ v hs.1, fun m hm => tableStable_vectorTable ?_ σ j t v (hs.2 m hm)⟩
  refine (Nat.add_le_add_left (rowCount_le d B m) _).trans ?_
  rw [← offset_succ]
  exact Nat.mul_le_mul_right _ hm

theorem rowFrame_add {σ : State} (h : RowFrame F Λ B i σ)
    (ht : VectorTable 23 (tableOffset d B i) (reductionRadius d B i) (redS Λ i) σ) :
    RowFrame F Λ B (i + 1) σ := by
  refine ⟨h.1, fun m hm => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
  · exact h.2 m hm
  · exact ht

omit [NeZero d] in
theorem position_var {k : ℕ} (h : k < 109 ∨ 111 < k) :
    VarStable (TablePosition d B i) k := by
  rintro σ v ⟨ha, hb, hc⟩
  exact ⟨(write_var_ne (by omega) _).trans ha, (write_var_ne (by omega) _).trans hb,
    (write_var_ne (by omega) _).trans hc⟩

omit [NeZero d] in
theorem position_array (a : ℕ) : ArrayStable (TablePosition d B i) a :=
  (arrayStable_var _ _ _).and ((arrayStable_var _ _ _).and (arrayStable_var _ _ _))

theorem generatorData_var {k R o : ℕ} (h : k ≠ 103 ∧ k ≠ 104 ∧ k ≠ 106 ∧ k ≠ 107) :
    VarStable (GeneratorData Λ i R o) k :=
  (varStable_slot _ _ _).and ((varStable_var h.1 _).and ((varStable_var h.2.1 _).and
    ((varStable_var h.2.2.1 _).and (varStable_var h.2.2.2 _))))

theorem generatorData_array {a R o : ℕ} (h : a ≠ 18) :
    ArrayStable (GeneratorData Λ i R o) a :=
  (arrayStable_slot h _).and ((arrayStable_var _ _ _).and ((arrayStable_var _ _ _).and
    ((arrayStable_var _ _ _).and (arrayStable_var _ _ _))))

def NextRow (F : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (B i : ℕ) (σ : State) : Prop :=
  ((RowFrame F Λ B (i + 1) σ ∧ σ.arrays 1 80 = i) ∧ TablePosition d B (i + 1) σ) ∧
    GeneratorData Λ i (reductionRadius d B (i + 1)) (tableOffset d B i) σ

theorem nextRow_var (hf : ReductionOuter Λ L B Q base F) {k : ℕ}
    (h : k = 70 ∨ k = 71 ∨ k = 101 ∨ k = 102 ∨ k = 105 ∨ k = 108) :
    VarStable (NextRow F Λ B i) k :=
  (((rowFrame_var (hf.vars k (by omega))).and (varStable_var (by omega) _)).and
    (position_var (by omega))).and (generatorData_var (by omega))

theorem nextRow_array (hf : ReductionOuter Λ L B Q base F) {a : ℕ} (h1 : 19 ≤ a) (h2 : a ≤ 22) :
    ArrayStable (NextRow F Λ B i) a :=
  (((rowFrame_array (hf.arrays a (by omega) (by omega)) (by omega)).and
    (arrayStable_var _ _ _)).and (position_array _)).and (generatorData_array (by omega))

theorem nextRow_tableInput (hf : ReductionOuter Λ L B Q base F) :
    TableInput d Q base (tableOffset d B (i + 1)) (reductionRadius d B (i + 1))
      (NextRow F Λ B i) := by
  refine ⟨fun σ h => hf.dim σ h.1.1.1.1, fun _ h => h.1.2.1, fun _ h => h.1.2.2.1,
    fun _ h => h.1.2.2.2, nextRow_var hf (by decide), nextRow_var hf (by decide),
    nextRow_var hf (by decide), nextRow_array hf (by decide) (by decide), ?_⟩
  intro σ j t v h
  exact ⟨⟨⟨rowFrame_table (hf.arrays 23 (by decide) (by decide)) σ j t v h.1.1.1,
    arrayStable_var _ _ 23 σ _ v h.1.1.2⟩, position_array 23 σ _ v h.1.2⟩,
    generatorData_array (a := 23) (by decide) σ _ v h.2⟩

theorem nextRow_reductionInput (hf : ReductionOuter Λ L B Q base F) (hi : i < d)
    (z : Fin d → ℤ) :
    ReductionInput Λ i (reductionRadius d B (i + 1)) (tableOffset d B i) z Q base
      (fun σ => NextRow F Λ B i σ ∧ Slot d 19 z σ) := by
  refine ⟨fun σ h => hf.dim σ h.1.1.1.1.1, fun _ h => h.1.2.2.1, fun _ h => h.1.2.2.2.1,
    fun _ h => h.1.2.2.2.2.1, fun _ h => h.1.2.2.2.2.2, fun _ h => h.1.2.1, fun _ h => h.2,
    fun σ h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← reductionRadius_succ hi]
    exact h.1.1.1.1.2 i (Nat.lt_succ_self _)
  all_goals first
    | exact (nextRow_var hf (by decide)).and (varStable_slot _ _ _)
    | exact (nextRow_array hf (by decide) (by decide)).and (arrayStable_slot (by decide) _)

end B0180.Ram
