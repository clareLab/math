module

public import B0180.Algorithm.WorkingRadius
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements

variable {d n Q base K j U c : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n}

def WorkingCenter (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (σ : State) : Prop :=
  CenterStart s K j x σ ∧ σ.arrays 1 114 = ((radiusMultiplier d * scl K j : ℕ) : ℤ)

def BlockInput (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (σ : State) : Prop :=
  RegionReady s x (scl K j) (radiusMultiplier d * scl K j) (WorkingCenter s K j x) σ ∧
    RegionTable s x (scl K j) σ

def BlockOutput (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (σ : State) : Prop :=
  ((ScaleData s K j σ ∧ σ.arrays 1 50 = x.1) ∧ RegionTable s x (scl K j) σ) ∧
    Answers s K j (x.1 + 1) σ

theorem centerStart_var {k : ℕ} (h : 50 < k) : VarStable (CenterStart s K j x) k := by
  intro σ v hs
  exact ⟨⟨scaleData_var (by omega) σ v hs.1.1, (write_var_ne (by omega) _).trans hs.1.2⟩,
    hs.2.write _ _⟩

theorem centerStart_array {a : ℕ} (h : 9 ≤ a ∧ a ≤ 27) : ArrayStable (CenterStart s K j x) a := by
  intro σ i v hs
  refine ⟨⟨scaleData_array (by omega) σ i v hs.1.1, arrayStable_var _ _ a σ i v hs.1.2⟩,
    ⟨sourceFlags_write_other hs.2.1.1 (by omega) _, fun y p => ?_⟩, fun k p hp => ?_⟩
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact hs.2.1.2 y p
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact hs.2.2 k p hp

theorem workingCenter_input :
    RegionInput s x (scl K j) (radiusMultiplier d * scl K j) (WorkingCenter s K j x) := by
  have v : ∀ k, 50 < k → k ≠ 114 → VarStable (WorkingCenter s K j x) k :=
    fun k hk hne => (centerStart_var hk).and (varStable_var hne _)
  have a : ∀ t, 9 ≤ t → t ≤ 27 → ArrayStable (WorkingCenter s K j x) t :=
    fun t h1 h2 => (centerStart_array ⟨h1, h2⟩).and (arrayStable_var _ _ _)
  have back : ∀ σ, WorkingCenter s K j x σ → FixedData s K σ := fun _ h => h.1.1.1.1.1
  have inp : CenterInput s x (scl K j) (WorkingCenter s K j x) :=
    ⟨fun σ h => (back σ h).input, fun _ h => h.1.1.2, fun _ h => h.1.1.1.1.2,
      fun k h1 h2 => v k h1 (by omega), fun t h1 h2 => a t h1 (by omega)⟩
  exact ⟨⟨inp, fun σ h => (back σ h).pow, fun σ h => (back σ h).tau, fun _ h => h.2,
      fun k h1 _ h2 => v k (by omega) h2, fun t h1 h2 => a t (by omega) (by omega)⟩,
    fun σ h => (back σ h).c0, fun k h1 _ => v k (by omega) (by omega),
    fun t h1 h2 => a t (by omega) h2⟩

theorem blockOutput_var : VarStable (BlockOutput s K j x) 123 := by
  intro σ v h
  refine ⟨⟨⟨scaleData_var (by decide) σ v h.1.1.1, (write_var_ne (by decide) _).trans h.1.1.2⟩,
    fun p => ?_⟩, fun i p hp => ?_⟩
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h.1.2 p
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h.2 i p hp

theorem blockOutput_array {a : ℕ} (ha : a = 8 ∨ a = 28) : ArrayStable (BlockOutput s K j x) a := by
  intro σ m v h
  refine ⟨⟨⟨scaleData_array (by omega) σ m v h.1.1.1, arrayStable_var _ _ a σ m v h.1.1.2⟩,
    fun p => ?_⟩, fun i p hp => ?_⟩
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h.1.2 p
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h.2 i p hp

def blockCommand (put : Command) :=
  Command.seq (.seq (.seq workingRadius centerRegion) put) recordCommand

def blockCost (d U : ℕ) :=
  workingRadiusCost d + centerRegionCost d 1 1 (radiusMultiplier d) + U + 360

def BlockSpec (put : Command) (s : Fin d → Equiv.Perm (Fin n)) (K j Q base U : ℕ) : Prop :=
  ∀ x ∈ cent s K j, Triple Q base put (BlockInput s K j x)
    (fun σ => BlockOutput s K j x σ ∧ Coverage s K j x.1 σ) (U * (n + 1) ^ 2)

theorem triple_block {put : Command} (hd : 2 ≤ d) (hc : 10 ≤ c)
    (hQ : Q = (n + 2) ^ 2 ^ (d * c)) (hb : Sizes d n Q base) (hn : n * n + n < Q)
    (hnc : ¬PairwiseCommuting s) (hj : j ≤ scaleIndex s)
    (hp : BlockSpec put s (scaleIndex s) j Q base U) :
    CenterStepSpec (blockCommand put) s (scaleIndex s) j Q base (blockCost d U) := by
  intro x hx
  let k := scaleIndex s
  have hr := one_le_scl k j
  have init := triple_workingRadius (F := CenterStart s k j x) hd hc hQ
    (centerStart_var (by decide)) (centerStart_var (by decide)) (centerStart_var (by decide))
    (fun σ h => val_inputDim h.1.1.1.1.input.1 hb)
    (fun _ h => h.1.1.1.2) (scale_le_card hnc j)
  have region := centerRegion_of_scale hd hc (workingCenter_input (K := k) (j := j))
    hb (cent_spec hx).1 hr (scale_pow_le hnc j) (radiusMultiplier_ge hd).1
    (radiusMultiplier_ge hd).2 (radiusMultiplier_mul_le d (scale_le_card hnc j)) hQ
  have record := triple_record (F := BlockOutput s k j x) hj hx hn blockOutput_var
    (blockOutput_array (by decide)) (blockOutput_array (by decide))
    (fun σ h => val_inputSize h.1.1.1.1.1.input.1 hb) (fun _ h => h.1.2)
    (fun _ h => h.1.1.2) (fun _ h => h.1.1.1.1.2)
  refine (((init.seq region).seq (hp x hx)).seq record).mono
    (fun _ h => h) (fun _ h => ⟨h.1.1.1.1, h.2, h.1.2⟩) ?_
  have h1 := Nat.mul_le_mul_left (workingRadiusCost d) (show 1 ≤ (n + 1) ^ 2 by nlinarith)
  have h2 := Nat.mul_le_mul_left (centerRegionCost d 1 1 (radiusMultiplier d))
    (show n ^ 2 ≤ (n + 1) ^ 2 by nlinarith)
  unfold blockCost
  nlinarith

theorem polyTime_of_block (put : Command) (A c : ℕ) (hA : 3 ≤ A) (hc : 10 ≤ c)
    (hw : (correctionCommand (blockCommand put)).wf A 0 = true)
    (h : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ U : ℕ, ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)),
      ¬PairwiseCommuting s → ∀ j ≤ scaleIndex s,
        BlockSpec put s (scaleIndex s) j ((n + 2) ^ 2 ^ (d * c)) (2 + 2 * d * n) U) :
    CorrectionProgram (fun d => 2 ^ (d * c + 1) + 3 * d + 2 * A + 10) := by
  refine polyTime_of_center (blockCommand put) A c hA hc hw fun d _ hd => ?_
  obtain ⟨U, hu⟩ := h d hd
  refine ⟨blockCost d U, fun n s hnc j hj => ?_⟩
  have g := globalBounds n hd hc
  exact triple_block hd hc rfl g.sizes g.history hnc hj (hu n s hnc j hj)

end B0180.Ram
