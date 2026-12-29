module

public import B0180.Algorithm.CutStages

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}

def SetupState (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (σ : State) : Prop :=
  (SetupBase s K j x σ ∧ ConstantValues d (levC s x (scl K j)) σ) ∧
    ∀ i ≤ lev (latC s x (scl K j)) (2 * scl K j), PivFlags i (Piv (latC s x (scl K j)) i) σ

theorem SetupBase.fixed {σ : State} (h : SetupBase s K j x σ) : FixedData s K σ :=
  h.frame.1.1.1.1.1

theorem SetupBase.input {σ : State} (h : SetupBase s K j x σ) : BaseFrame s σ := h.fixed.input

theorem SetupBase.center {σ : State} (h : SetupBase s K j x σ) : σ.arrays 1 50 = x.1 :=
  h.frame.1.1.2

theorem SetupBase.scale {σ : State} (h : SetupBase s K j x σ) : σ.arrays 1 40 = scl K j :=
  h.frame.1.1.1.1.2

theorem SetupBase.region {σ : State} (h : SetupBase s K j x σ) :
    RegionTable s x (scl K j) σ := h.frame.1.2.1

theorem SetupBase.coverage {σ : State} (h : SetupBase s K j x σ) :
    Coverage s K j x.1 σ := h.frame.1.2.2

theorem SetupBase.radius {σ : State} (h : SetupBase s K j x σ) :
    σ.arrays 1 118 = ((c0B d * scl K j : ℕ) : ℤ) := h.frame.2

theorem setupState_var {k : ℕ} (hk : SetupVar k) (h1 : k ≠ 140) (h2 : k ≠ 163) (h3 : k ≠ 166)
    (h4 : k ≠ 167) (h5 : k ≠ 168) : VarStable (SetupState s K j x) k := fun σ v h =>
  ⟨⟨setupBase_var hk σ v h.1.1, constantValues_var ⟨h1, h2, h3, h4, h5⟩ σ v h.1.2⟩,
    fun i hi t => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2 i hi t⟩

theorem setupState_array {b : ℕ} (hb : SetupArray b) (h48 : b ≠ 48) :
    ArrayStable (SetupState s K j x) b := fun σ i v h =>
  ⟨⟨setupBase_array hb σ i v h.1.1, constantValues_array σ i v h.1.2⟩,
    fun i' hi t => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2 i' hi t⟩

def headCost (d : ℕ) := 1500 + d * d * 110 + flagsCost d

theorem triple_setupHead (hb : Sizes d n Q base) (hQ : 2 ^ (4 * (d + 4) ^ 2) ≤ Q)
    (hL : (lev (latC s x (scl K j)) (2 * scl K j) + 1) * d < Q) :
    Triple Q base (.seq setupConstants flagsCommand) (BlockInput s K j x)
      (SetupState s K j x) (headCost d) := by
  have ci : ConstantInput d (levC s x (scl K j)) Q base (SetupBase s K j x) :=
    ⟨fun σ h => val_inputDim h.input.1 hb, fun σ h => h.fixed.pow, fun σ h => h.fixed.tau,
      fun σ h => h.fixed.c0, fun σ h => h.fixed.c1, fun σ h => h.level,
      fun k hk => setupBase_var (by unfold SetupVar; omega)⟩
  have c1 := triple_setupConstants ci hQ
  have fi : FlagInput (latC s x (scl K j)) (2 * scl K j) (lev (latC s x (scl K j)) (2 * scl K j))
      Q base (fun σ => SetupBase s K j x σ ∧ ConstantValues d (levC s x (scl K j)) σ) :=
    ⟨fun σ h => val_inputDim h.1.input.1 hb, fun σ h => h.1.chain.2.2, fun σ h => h.1.top,
      le_rfl, fun k hk => (setupBase_var (by unfold SetupVar; omega)).and
        (constantValues_var (by omega)),
      (setupBase_array (by unfold SetupArray; omega)).and constantValues_array⟩
  have f1 := triple_flagsCommand fi hL
  exact (c1.seq f1).mono (fun σ h => setupBase_of_input h) (fun σ h => ⟨h.1, h.2⟩) le_rfl

theorem positiveSetup_state (hb : Sizes d n Q base) :
    PositiveSetup s x (scl K j) Q base (SetupState s K j x) :=
  { input := fun σ h => h.1.1.input
    center := fun σ h => h.1.1.center
    proj := ⟨fun σ h => val_inputDim h.1.1.input.1 hb, fun σ h => h.1.1.level,
      fun σ h m hm t => h.1.1.chain.2.1 m (lt_of_lt_of_le hm (lev_mono _ (by omega))) t,
      fun σ h m hm => h.1.1.chain.2.2 m (lt_of_lt_of_le hm (lev_mono _ (by omega))),
      fun σ h => h.1.1.den,
      fun k hk => setupState_var (by unfold SetupVar; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega),
      fun a ha => setupState_array (by unfold SetupArray; omega) (by omega)⟩
    radius := fun σ h => h.1.1.radius
    flags := fun σ h => h.2 _ (lev_mono _ (by omega))
    vars := fun k hk => setupState_var (by unfold SetupVar; omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    arrays := fun b hb' => setupState_array (by unfold SetupArray; omega) (by omega) }

theorem listInput_state (hb : Sizes d n Q base) {c : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop} :
    ListInput s K j x Q base (fun σ => SetupState s K j x σ ∧ CutList 50 0 c f0 P σ) :=
  ⟨fun σ h => val_inputSize h.1.1.1.input.1 hb, fun σ h => h.1.1.1.region,
    fun σ h => h.1.1.1.coverage.2,
    fun k hk => (setupState_var (by unfold SetupVar; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).and (varStable_cutList (by omega)),
    (setupState_array (by unfold SetupArray; omega) (by omega)).and
      (arrayStable_cutList (by decide))⟩

end B0180.Ram
