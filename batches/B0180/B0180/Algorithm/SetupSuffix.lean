module

public import B0180.Algorithm.SetupPrefix

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}

def NeighborState (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (g : ℕ → Fin n)
    (m : ℕ) (σ : State) : Prop :=
  (SetupState s K j x σ ∧ CenterTable s K g m σ) ∧ σ.arrays 1 195 = m

theorem neighborState_var {g : ℕ → Fin n} {m k : ℕ} (hk : SetupVar k) (h1 : k ≠ 140)
    (h2 : k ≠ 163) (h3 : k ≠ 166) (h4 : k ≠ 167) (h5 : k ≠ 168) (h6 : k ≠ 195) :
    VarStable (NeighborState s K j x g m) k := fun σ v h =>
  ⟨⟨setupState_var hk h1 h2 h3 h4 h5 σ v h.1.1, centerTable_var h.1.2 v⟩,
    (write_var_ne (Ne.symm h6) _).trans h.2⟩

theorem neighborState_array {g : ℕ → Fin n} {m b : ℕ} (hb : SetupArray b) (h48 : b ≠ 48)
    (h59 : b ≠ 59) : ArrayStable (NeighborState s K j x g m) b := fun σ i v h =>
  ⟨⟨setupState_array hb h48 σ i v h.1.1, centerTable_write h.1.2 (Or.inl h59) v⟩,
    arrayStable_var _ _ _ σ i v h.2⟩

theorem stepFrame_state (hb : Sizes d n Q base) {g : ℕ → Fin n} {m : ℕ} :
    StepFrame s K j x g m (radiusMultiplier d * scl K j) Q base (NeighborState s K j x g m) :=
  { input := fun σ h => h.1.1.1.1.input
    dim := fun σ h => val_inputDim h.1.1.1.1.input.1 hb
    center := fun σ h => h.1.1.1.1.center
    scale := fun σ h => h.1.1.1.1.scale
    c0 := fun σ h => h.1.1.1.1.fixed.c0
    c1 := fun σ h => h.1.1.1.1.fixed.c1
    table := fun σ h => h.1.2
    flags := fun σ h => h.1.1.2
    top := fun σ h => h.1.1.1.1.top
    level := ⟨fun σ h => val_inputDim h.1.1.1.1.input.1 hb, fun σ h => h.1.1.1.1.chain.1,
      fun σ h => h.1.1.1.1.chain.2.2, fun σ h => h.1.1.1.2.2.2.2.1,
      fun σ h => h.1.1.1.1.fixed.tau, fun σ h => h.1.1.1.1.factor,
      fun σ h => h.1.1.1.1.bound, fun σ h => h.1.1.1.1.stride,
      fun k hk => neighborState_var (by unfold SetupVar; omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega),
      neighborState_array (by unfold SetupArray; omega) (by omega) (by omega)⟩
    heights := fun σ h => h.1.1.1.1.heights.1
    tables := fun σ h => h.1.1.1.1.tables
    low := fun σ h => h.1.1.1.2.2.2.2.2
    width := fun σ h => h.1.1.1.2.2.2.1
    count := fun σ h => h.1.1.1.2.1
    vars := fun k hk => by
      unfold StepVar PrepVar UpperVar at hk
      exact neighborState_var (by unfold SetupVar; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    arrays := fun b hb' => by
      unfold StepArray at hb'
      exact neighborState_array (by unfold SetupArray; omega) (by omega) (by omega) }

def descentPrep : Command :=
  .seq (.assign 152 0) (.seq (.assign 153 (.var 150)) (.assign 166 (.var 163)))

def DescentReady (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (σ : State) : Prop :=
  ((SetupBase s K j x σ ∧ σ.arrays 1 167 = qB d ∧ σ.arrays 1 168 = sgB d ∧
    σ.arrays 1 140 = levC s x (scl K j)) ∧
    ∀ i ≤ lev (latC s x (scl K j)) (2 * scl K j), PivFlags i (Piv (latC s x (scl K j)) i) σ) ∧
    σ.arrays 1 166 = kD d

theorem descentReady_var {k : ℕ} (hk : SetupVar k) (h1 : k ≠ 140) (h3 : k ≠ 166)
    (h4 : k ≠ 167) (h5 : k ≠ 168) : VarStable (DescentReady s K j x) k := fun σ v h =>
  ⟨⟨⟨setupBase_var hk σ v h.1.1.1, (write_var_ne (Ne.symm h4) _).trans h.1.1.2.1,
    (write_var_ne (Ne.symm h5) _).trans h.1.1.2.2.1,
    (write_var_ne (Ne.symm h1) _).trans h.1.1.2.2.2⟩,
    fun i hi t => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.1.2 i hi t⟩,
    (write_var_ne (Ne.symm h3) _).trans h.2⟩

theorem descentReady_array {b : ℕ} (hb : SetupArray b) (h48 : b ≠ 48) :
    ArrayStable (DescentReady s K j x) b := fun σ i v h =>
  ⟨⟨⟨setupBase_array hb σ i v h.1.1.1, arrayStable_var _ _ _ σ i v h.1.1.2.1,
    arrayStable_var _ _ _ σ i v h.1.1.2.2.1, arrayStable_var _ _ _ σ i v h.1.1.2.2.2⟩,
    fun i' hi t => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.1.2 i' hi t⟩,
    arrayStable_var _ _ _ σ i v h.2⟩

theorem descentFrame_ready (hb : Sizes d n Q base) :
    DescentFrame (latC s x (scl K j)) (levC s x (scl K j)) (2 * scl K j)
      (radiusMultiplier d * scl K j) Q base (DescentReady s K j x) :=
  { level := ⟨fun σ h => val_inputDim h.1.1.1.input.1 hb, fun σ h => h.1.1.1.chain.1,
      fun σ h => h.1.1.1.chain.2.2, fun σ h => h.1.1.2.2.1, fun σ h => h.1.1.1.fixed.tau,
      fun σ h => h.1.1.1.factor, fun σ h => h.1.1.1.bound, fun σ h => h.1.1.1.stride,
      fun k hk => descentReady_var (by unfold SetupVar; omega) (by omega) (by omega)
        (by omega) (by omega),
      descentReady_array (by unfold SetupArray; omega) (by omega)⟩
    heights := fun σ h => h.1.1.1.heights.1
    tables := fun σ h => h.1.1.1.tables
    top := fun σ h => h.1.1.2.2.2
    width := fun σ h => h.2
    count := fun σ h => h.1.1.2.1
    vars := fun k hk => by
      unfold DescentVar at hk
      exact descentReady_var (by unfold SetupVar; omega) (by omega) (by omega) (by omega)
        (by omega)
    arrays := fun b hb' => descentReady_array (by unfold SetupArray; omega) (by omega) }

theorem triple_descentPrep {g : ℕ → Fin n} {m c : ℕ} {f0 : ℕ → Cut d}
    {A : Finset (Cut d)} {cap : ℕ → ℕ} (hc : c ≤ cap 0) :
    Triple Q base descentPrep
      (fun σ => NeighborState s K j x g m σ ∧ CutList 50 0 c f0 (· ∈ A) σ)
      (DescentState (latC s x (scl K j)) (levC s x (scl K j)) (radiusMultiplier d * scl K j)
        A cap (DescentReady s K j x) 0) 100 := by
  rintro σ ⟨hN, hA⟩
  obtain ⟨f, top, -, htop, -, hmem, hAL⟩ := hA.exists_empty_suffix
  obtain ⟨top', h150, htop3, htop4⟩ := hAL.top_le
  have e : top' = top := by omega
  subst e
  let H0 := fun τ => (SetupState s K j x τ ∧ CutList 50 top' 0 f (fun _ => False) τ) ∧
    τ.arrays 1 150 = top'
  let H1 := fun τ => H0 τ ∧ τ.arrays 1 152 = (0 : ℕ)
  let H2 := fun τ => H1 τ ∧ τ.arrays 1 153 = top'
  have a1 : Triple Q base (.assign 152 0) H0 H1 20 :=
    (Triple.assign fun τ h => ⟨⟨⟨setupState_var (by unfold SetupVar; omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) τ _ h.1.1, h.1.2.write_var (by decide) _⟩,
      (write_var_ne (by decide) _).trans h.2⟩, by rw [write_var_self]; rfl⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  have a2 : Triple Q base (.assign 153 (.var 150)) H1 H2 20 :=
    (Triple.assign fun τ h => ⟨⟨⟨⟨setupState_var (by unfold SetupVar; omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) τ _ h.1.1.1, h.1.1.2.write_var (by decide) _⟩,
      (write_var_ne (by decide) _).trans h.1.2⟩, (write_var_ne (by decide) _).trans h.2⟩,
      by rw [write_var_self, Term.val_var]; exact h.1.2⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  have a3 : Triple Q base (.assign 166 (.var 163)) H2
      (DescentState (latC s x (scl K j)) (levC s x (scl K j)) (radiusMultiplier d * scl K j)
        A cap (DescentReady s K j x) 0) 20 := by
    refine (Triple.assign fun τ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨⟨⟨⟨⟨⟨hSB, hCV⟩, hFl⟩, hAL'⟩, h150'⟩, h152'⟩, h153'⟩ := h
    have w : ∀ k', k' ≠ 166 → (τ.write 1 166 ((Term.var 163).val Q base τ)).arrays 1 k' =
        τ.arrays 1 k' := fun k' hk' => write_var_ne hk' _
    refine ⟨⟨⟨⟨setupBase_var (by unfold SetupVar; omega) τ _ hSB, (w 167 (by decide)).trans hCV.1,
      (w 168 (by decide)).trans hCV.2.2.2.1, (w 140 (by decide)).trans hCV.2.2.2.2⟩,
      fun i hi t => by rw [State.write_arrays, ite_eq_right (by omega)]; exact hFl i hi t⟩,
      by rw [write_var_self, Term.val_var]; exact hCV.2.1⟩, f,
      fun t => if t = 0 then 0 else top', ⟨rfl, fun t' ht' => ?_, fun t' ht' => ?_,
      hAL'.write_var (by decide) _, (w 152 (by decide)).trans h152',
      (w 153 (by decide)).trans h153', fun t' ht' => absurd ht' (Nat.not_lt_zero _),
      fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩, ?_⟩
    · have : t' = 0 := by omega
      subst this
      show 0 ≤ top'
      omega
    · have : t' = 0 := by omega
      subst this
      show SegmentIs f 0 top' A
      exact hmem
    · show top' ≤ cap 0
      omega
  have pre : H0 σ := ⟨⟨hN.1.1, hAL⟩, h150⟩
  exact (a1.seq (a2.seq a3)).mono (fun _ h => h) (fun _ h => h) (by omega) σ pre

end B0180.Ram
