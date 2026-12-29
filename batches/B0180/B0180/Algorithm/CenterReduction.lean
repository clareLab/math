module

public import B0180.Algorithm.ReductionConstants
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base r B : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n} {F : State → Prop}

structure CenterSetup (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r B : ℕ)
    (F : State → Prop) : Prop where
  input : CenterInput s x r F
  pow : ∀ σ, F σ → σ.arrays 1 12 = ((2 ^ d : ℕ) : ℤ)
  tau : ∀ σ, F σ → σ.arrays 1 30 = B0180.tau d
  bound : ∀ σ, F σ → σ.arrays 1 114 = B
  vars : ∀ k, 101 ≤ k → k ≤ 117 → k ≠ 114 → VarStable F k
  arrays : ∀ a, 18 ≤ a → a ≤ 23 → ArrayStable F a

def prepareReduction : Command := .seq reductionConstants strideCommand

def centerReduction : Command := .seq (.seq latticeCommand prepareReduction) reductionTablesCommand

def centerReductionCost (d r B : ℕ) :=
  latticeCost d r + (500 + (d * d + 1) * 110 + (200 + d * 310)) + reductionTablesCost d B

def CenterTables (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r B : ℕ) (F : State → Prop)
    (σ : State) : Prop :=
  let M := latC s x r
  let L := lev M (2 * r)
  RowFrame (fun τ => ReductionFactors (LatticeData s x r F) d τ ∧
    τ.arrays 1 115 = rowCount d B 0) M B (L + 1) σ

theorem latticeData_var (hf : CenterSetup s x r B F) {k : ℕ}
    (hk : 70 ≤ k ∧ k ≤ 73 ∨ k = 80 ∨ 101 ≤ k ∧ k ≤ 117 ∧ k ≠ 114) :
    VarStable (LatticeData s x r F) k := by
  have v : VarStable F k := by
    by_cases h : k ≤ 100
    · exact hf.input.vars _ (by omega) h
    · exact hf.vars _ (by omega) (by omega) (by omega)
  exact (((v.and (varStable_var (by omega) _)).and (varStable_var (by omega) _)).and
    (varStable_tables _ _ _)).and (varStable_heights _ _ _)

theorem latticeData_array (hf : CenterSetup s x r B F) {a : ℕ} (h1 : 18 ≤ a) (h2 : a ≤ 23) :
    ArrayStable (LatticeData s x r F) a := by
  let M := latC s x r
  let L := lev M (2 * r)
  have ht : ArrayStable (HeightTables M L) a :=
    (arrayStable_rows (by omega) _ _).and ((arrayStable_entries (by omega) _ _).and
      (arrayStable_entries (by omega) _ _))
  exact ((((hf.arrays a h1 h2).and (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)).and
    (arrayStable_tables _ _ (by omega) (by omega) (by omega))).and ht

theorem triple_centerReduction (hf : CenterSetup s x r B F) (hb : Sizes d n Q base)
    (hx : DefectFree s x (aB d * r)) (hl : LatticeBounds d r Q) (hq : ReductionSizes d B Q)
    (hB : 1 ≤ B) (hr : 2 * r ≤ B) :
    Triple Q base centerReduction F (CenterTables s x r B F) (centerReductionCost d r B) := by
  let M := latC s x r
  let L := lev M (2 * r)
  let G := LatticeData s x r F
  let H := fun σ => ReductionFactors G d σ ∧ σ.arrays 1 115 = rowCount d B 0
  have lat := triple_lattice hf.input hb hx hl
  have back : ∀ σ, G σ → F σ := fun _ h => h.1.1.1.1
  have p : RadiusInput d B Q base G :=
    ⟨fun σ h => val_inputDim (hf.input.base σ (back σ h)).1 hb,
      fun σ h => hf.pow σ (back σ h), fun σ h => hf.tau σ (back σ h),
      fun σ h => hf.bound σ (back σ h), fun k hk => latticeData_var hf (by omega)⟩
  have prep := (triple_reductionConstants p (NeZero.pos d) hB hq).seq
    (triple_stride p (NeZero.pos d) hq)
  have toG : ∀ σ, H σ → G σ := fun _ h => h.1.1.1
  have outer : ReductionOuter M L B Q base H :=
    ⟨fun σ h => p.dim σ (toG σ h), fun σ h => (toG σ h).1.2.1, fun σ h => (toG σ h).2.1,
      fun σ h => (toG σ h).1.2.2.2, fun σ h => (toG σ h).1.1.2, fun _ h => h.1.1.2,
      fun _ h => h.1.2, fun σ h => p.bound σ (toG σ h), fun _ h => h.2, fun k hk =>
        (((latticeData_var hf (k := k) (by omega)).and (varStable_var (by omega) _)).and
          (varStable_var (by omega) _)).and (varStable_var (by omega) _),
      fun a h1 h2 => (((latticeData_array hf h1 h2).and (arrayStable_var _ _ _)).and
        (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)⟩
  exact (lat.seq prep).seq (triple_reductionTables outer hq (lev_mono M hr))

theorem centerReductionCost_le (d A : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (hn : r ^ d ≤ n) :
    centerReductionCost d r (A * r) ≤ centerReductionCost d 1 A * n ^ 2 := by
  have h : r ≤ r ^ d := by simpa using Nat.pow_le_pow_right hr hd
  have hred := (reductionTablesCost_le d A hr).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn (h.trans hn)))
  unfold centerReductionCost
  rw [Nat.add_mul _ _ (n ^ 2), Nat.add_mul _ _ (n ^ 2)]
  refine Nat.add_le_add (Nat.add_le_add (latticeCost_le_sq hd hr hn) ?_) ?_
  · exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  · rwa [sq]

theorem centerReduction_wf : centerReduction.wf 26 0 = true := by decide

end B0180.Ram
