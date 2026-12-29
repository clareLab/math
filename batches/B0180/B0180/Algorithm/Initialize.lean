module

public import B0180.Algorithm.Output
public import B0180.Algorithm.Parameters
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base K : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}

structure FixedData (s : Fin d → Equiv.Perm (Fin n)) (K : ℕ) (σ : State) : Prop where
  input : BaseFrame s σ
  defect : SourceFlags 1 (IsDefect s) σ
  pow : σ.arrays 1 12 = ((2 ^ d : ℕ) : ℤ)
  index : σ.arrays 1 15 = K
  tau : σ.arrays 1 30 = B0180.tau d
  c0 : σ.arrays 1 33 = c0B d
  c1 : σ.arrays 1 34 = c1B d
  rho : σ.arrays 1 35 = kRho d
  bound : σ.arrays 1 36 = aB d

omit [NeZero d] in
theorem fixed_var {k : ℕ} (hk : k = 14 ∨ 40 ≤ k) : VarStable (FixedData s K) k := by
  intro σ v h
  refine ⟨h.input.write_var k v, sourceFlags_write_var h.defect v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [write_var_ne (by omega)]
  exact h.pow
  exact h.index
  exact h.tau
  exact h.c0
  exact h.c1
  exact h.rho
  exact h.bound

omit [NeZero d] in
theorem fixed_array {a : ℕ} (ha : 2 ≤ a) : ArrayStable (FixedData s K) a := by
  intro σ i v h
  refine ⟨h.input.write_array (by omega) i v, sourceFlags_write_other h.defect (by omega) _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [State.write_arrays, ite_eq_right (by omega)]
  exact h.pow
  exact h.index
  exact h.tau
  exact h.c0
  exact h.c1
  exact h.rho
  exact h.bound

def startCommand := Command.seq (.seq (.seq inverseCommand defectCommand) scalePhase)
      constantsCommand

def startCost (d n : ℕ) := 100 + d * (200 + n * 300) + (100 + n * (300 + d * (200 + d * 13000))) +
  (300 + n * 1300 + d * 200) + (100 + d * 200 + 2000)

def ScaleStart (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (σ : State) : Prop :=
  FixedData s K σ ∧ PartialCover s K j 0 σ

theorem triple_start (hb : Sizes d n Q base) (hp : (n + 1) * 2 ^ d ≤ Q)
    (ht : 2 ^ ((d + 3) ^ 2) ≤ Q) (ha : aB d ≤ Q) :
    Triple Q base startCommand (fun σ => Input s σ ∧ ZeroInitialized d n σ)
      (ScaleStart s (scaleIndex s) 0) (startCost d n) := by
  let G := fun σ => ScaleBase s σ ∧ σ.arrays 1 15 = (scaleIndex s : ℤ)
  have init := ((triple_inverseCommand (s := s) hb).seq (triple_defectCommand hb)).seq
    (triple_scalePhase hb hp)
  have gv : ∀ k, 30 ≤ k → k ≤ 36 → VarStable G k := by
    intro k h1 h2 σ v h
    exact ⟨h.1.write (by omega) (by omega) _, (write_var_ne (by omega) _).trans h.2⟩
  have tauStep := triple_tauCommand (F := G) (s := s) hb
    (fun σ k v h1 h2 => gv k h1 (by omega) σ v) (fun _ h => h.1.1.1.1.1) ht
  let H := fun σ => G σ ∧ σ.arrays 1 30 = (tau d : ℤ)
  have bounds := triple_boundCommand (F := H) (s := s) hb
    (fun σ k v h1 h2 => ((gv k (by omega) h2).and (varStable_var (by omega) _)) σ v)
    (fun _ h => h.1.1.1.1.1.1) (NeZero.pos d) ha
  have setup : Triple Q base startCommand (Input s) (FixedData s (scaleIndex s)) (startCost d n) :=
    (init.seq (tauStep.seq (bounds.mono (fun _ h => ⟨h, h.2, h.1.1.2⟩) (fun _ h => h)
      le_rfl))).mono (fun _ h => h) (fun _ h =>
        ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2,
          h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩) le_rfl
  intro σ h
  obtain ⟨hf, hc⟩ := setup σ h.1
  refine ⟨⟨hf, ⟨fun p => ?_, fun y p => ?_⟩, fun i p hp => ?_⟩, hc⟩
  · rw [Command.exec_array_eq startCommand 8 (by decide), h.2.2 _ (by decide)]
    exact isFlag_zero.congr ⟨False.elim, fun ⟨_, he, _⟩ => processed_zero he⟩
  · rw [Command.exec_array_eq startCommand 28 (by decide), h.2.2 _ (by decide)]
    exact ⟨fun h => absurd h.1 processed_zero, fun _ => rfl⟩
  · obtain ⟨y, hy, -⟩ := hp
    exact absurd hy processed_zero

end B0180.Ram
