module

public import B0180.Algorithm.LevelPass
public import B0180.Algorithm.ImageFormula

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d n K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}

def BlockFrame (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (σ : State) : Prop :=
  ((ScaleData s K j σ ∧ σ.arrays 1 50 = x.1) ∧ RegionTable s x (scl K j) σ ∧
    Coverage s K j x.1 σ) ∧ σ.arrays 1 118 = ((c0B d * scl K j : ℕ) : ℤ)

theorem blockFrame_var {k : ℕ} (h1 : 40 < k) (h2 : k ≠ 50) (h3 : k ≠ 118) :
    VarStable (BlockFrame s K j x) k := by
  intro σ v h
  obtain ⟨⟨⟨hs, h50⟩, hr, hc1, hc2⟩, h118⟩ := h
  refine ⟨⟨⟨scaleData_var h1 σ v hs, (write_var_ne (Ne.symm h2) _).trans h50⟩, fun p => ?_,
    sourceFlags_write_var hc1 v, fun y p => ?_⟩, (write_var_ne (Ne.symm h3) _).trans h118⟩
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact hr p
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact hc2 y p

theorem blockFrame_array {b : ℕ} (h1 : 9 ≤ b) (h2 : b ≠ 24) (h3 : b ≠ 28) :
    ArrayStable (BlockFrame s K j x) b := by
  intro σ i v h
  obtain ⟨⟨⟨hs, h50⟩, hr, hc1, hc2⟩, h118⟩ := h
  refine ⟨⟨⟨scaleData_array (by omega) σ i v hs, arrayStable_var _ _ _ σ i v h50⟩, fun p => ?_,
    sourceFlags_write_other hc1 (by omega) v, fun y p => ?_⟩, arrayStable_var _ _ _ σ i v h118⟩
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact hr p
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact hc2 y p

theorem setupFrame_block {Q base : ℕ} (hb : Sizes d n Q base) :
    SetupFrame s K j x (BlockFrame s K j x) Q base := by
  refine ⟨⟨⟨fun σ h => h.1.1.1, fun σ h => h.1.1.2, fun σ h => h.1.2.1, fun σ h => h.1.2.2,
    blockFrame_var (by omega) (by omega) (by omega),
    blockFrame_array (by omega) (by omega) (by omega)⟩, fun σ h => h.2,
    fun k hk => blockFrame_var (by omega) (by omega) (by omega),
    blockFrame_array (by omega) (by omega) (by omega)⟩,
    fun σ h => val_inputDim h.1.1.1.1.1.input.1 hb,
    fun σ h => val_inputSize h.1.1.1.1.1.input.1 hb, fun k hk => ?_, fun b hb' => ?_⟩
  · unfold IsScratchVar IsLoadVar at hk
    exact blockFrame_var (by omega) (by omega) (by omega)
  · unfold IsScratchArray at hb'
    exact blockFrame_array (by omega) (by omega) (by omega)

structure SetupBase (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (σ : State) :
    Prop where
  frame : BlockFrame s K j x σ
  chain : Tables (latC s x (scl K j)) (lev (latC s x (scl K j)) (2 * scl K j)) σ
  heights : HeightTables (latC s x (scl K j)) (lev (latC s x (scl K j)) (2 * scl K j)) σ
  tables : ReductionTables (latC s x (scl K j)) (radiusMultiplier d * scl K j)
    (lev (latC s x (scl K j)) (2 * scl K j) + 1) σ
  level : σ.arrays 1 80 = levC s x (scl K j)
  active : σ.arrays 1 88 = levC s x (scl K j)
  top : σ.arrays 1 100 = lev (latC s x (scl K j)) (2 * scl K j)
  den : σ.arrays 1 98 = elimDen (cv (latC s x (scl K j))) (levC s x (scl K j))
  factor : σ.arrays 1 113 = reductionFactor d
  bound : σ.arrays 1 114 = ((radiusMultiplier d * scl K j : ℕ) : ℤ)
  stride : σ.arrays 1 115 = rowCount d (radiusMultiplier d * scl K j) 0

theorem setupBase_of_input {σ : State} (h : BlockInput s K j x σ) : SetupBase s K j x σ := by
  obtain ⟨⟨hA, h98⟩, hreg⟩ := h
  obtain ⟨⟨⟨⟨⟨hC, h80⟩, -⟩, -⟩, h118⟩, -⟩ := hA
  obtain ⟨⟨⟨⟨hL, -⟩, h113⟩, h115⟩, hRT⟩ := hC
  obtain ⟨⟨⟨⟨hW, h88⟩, h100⟩, hT⟩, hH⟩ := hL
  obtain ⟨⟨⟨hSD, h50⟩, hPC⟩, h114⟩ := hW
  exact ⟨⟨⟨⟨hSD, h50⟩, hreg, hPC.1⟩, h118⟩, hT, hH, hRT, h80, h88, h100, h98, h113, h114, h115⟩

def SetupVar (k : ℕ) : Prop :=
  40 < k ∧ k ≠ 50 ∧ k ≠ 80 ∧ k ≠ 88 ∧ k ≠ 98 ∧ k ≠ 100 ∧ k ≠ 113 ∧ k ≠ 114 ∧ k ≠ 115 ∧
    k ≠ 118

def SetupArray (b : ℕ) : Prop :=
  9 ≤ b ∧ (b < 12 ∨ 17 < b) ∧ b ≠ 23 ∧ b ≠ 24 ∧ b ≠ 28

theorem setupBase_var {k : ℕ} (hk : SetupVar k) : VarStable (SetupBase s K j x) k := by
  intro σ v h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hk
  have e : ∀ a i, a ≠ 1 → (σ.write 1 k v).arrays a i = σ.arrays a i := fun a i ha => by
    rw [State.write_arrays, ite_eq_right (fun h' => ha h'.1)]
  have w : ∀ k', k' ≠ k → (σ.write 1 k v).arrays 1 k' = σ.arrays 1 k' := fun k' hk' =>
    write_var_ne hk' v
  refine ⟨blockFrame_var h1 h2 h10 σ v h.frame, varStable_tables _ _ _ σ v h.chain,
    varStable_heights _ _ _ σ v h.heights, fun m hm u hu t => ?_, (w 80 (Ne.symm h3)).trans
    h.level, (w 88 (Ne.symm h4)).trans h.active, (w 100 (Ne.symm h6)).trans h.top,
    (w 98 (Ne.symm h5)).trans h.den, (w 113 (Ne.symm h7)).trans h.factor,
    (w 114 (Ne.symm h8)).trans h.bound, (w 115 (Ne.symm h9)).trans h.stride⟩
  rw [e _ _ (by decide)]
  exact h.tables m hm u hu t

theorem setupBase_array {b : ℕ} (hb : SetupArray b) : ArrayStable (SetupBase s K j x) b := by
  intro σ i v h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have e : ∀ a i', a ≠ b + 2 → (σ.write (b + 2) i v).arrays a i' = σ.arrays a i' :=
    fun a i' ha => by rw [State.write_arrays, ite_eq_right (fun h' => ha h'.1)]
  refine ⟨blockFrame_array h1 h4 h5 σ i v h.frame,
    arrayStable_tables _ _ (by omega) (by omega) (by omega) σ i v h.chain,
    ⟨fun m hm t => ?_, fun m hm => ?_, fun m hm => ?_⟩, fun m hm u hu t => ?_,
    (e 1 _ (by omega)).trans h.level, (e 1 _ (by omega)).trans h.active,
    (e 1 _ (by omega)).trans h.top, (e 1 _ (by omega)).trans h.den,
    (e 1 _ (by omega)).trans h.factor, (e 1 _ (by omega)).trans h.bound,
    (e 1 _ (by omega)).trans h.stride⟩
  · rw [e _ _ (by omega)]
    exact h.heights.1 m hm t
  · rw [e _ _ (by omega)]
    exact h.heights.2.1 m hm
  · rw [e _ _ (by omega)]
    exact h.heights.2.2 m hm
  · rw [e _ _ (by omega)]
    exact h.tables m hm u hu t

end B0180.Ram
