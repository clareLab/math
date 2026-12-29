module

public import B0190.Pictures.MatrixInterchange

@[expose] public section

namespace B0190.Statements.Diagram.FiniteReadings

noncomputable section

open scoped Classical
open CutStep

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (R : FiniteReadings E A p hn D)
  (ρ : ((x : α) × G x) → GL V k) (Δ : E)
  {S : Finset (Fin Δ.val.cells)} {i j : Fin Δ.val.cells}
  [Nonempty V] [NeZero N]

def interchangeError (Δ : Diagram P G a a) (M D : ℕ) : ℝ :=
  Fintype.card Δ.Edge * (1 / (M + 1 : ℝ)) * D

theorem matrixStep_pair (hs : Δ.val.IsCut S)
    (hi : Δ.val.Ready S i) (hj : Δ.val.Ready S j) (hij : i ≠ j) :
    rankDistance (R.matrixStep ρ Δ S i * R.matrixStep ρ Δ (insert i S) j)
      ((R.edgeCorrection ρ Δ S (some i))⁻¹ * (R.edgeCorrection ρ Δ S (some j))⁻¹ *
        (pmatHom k).toHomUnits ((R.cuts Δ).perm S i * (R.cuts Δ).perm (insert i S) j)) ≤
      interchangeError Δ.val M D := by
  unfold matrixStep
  rw [map_mul, ← mul_assoc, ← mul_assoc, rankDistance_mul_right, mul_assoc,
    mul_assoc (R.edgeCorrection ρ Δ S (some i))⁻¹, rankDistance_mul_left]
  exact R.edgeCorrection_transport ρ Δ hs hi hj hij

theorem matrixStep_interchange (hs : Δ.val.IsCut S)
    (hi : Δ.val.Ready S i) (hj : Δ.val.Ready S j) (hij : i ≠ j) :
    rankDistance (R.matrixStep ρ Δ S i * R.matrixStep ρ Δ (insert i S) j)
      (R.matrixStep ρ Δ S j * R.matrixStep ρ Δ (insert j S) i) ≤
      interchangeError Δ.val M D + ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D +
        interchangeError Δ.val M D) := by
  have he := R.matrixStep_pair ρ Δ hs hi hj hij
  have hf := R.matrixStep_pair ρ Δ hs hj hi hij.symm
  have hc := (R.edgeCorrection_comm ρ Δ (S := S) i j).inv_left.inv_right
  rw [hc.eq.symm, rankDistance_comm] at hf
  refine (rankDistance_triangle _ _ _).trans (add_le_add he
    ((rankDistance_triangle _ _ _).trans (add_le_add ?_ hf)))
  rw [rankDistance_mul_left]
  let C := R.cuts Δ
  let σ := C.perm S i * C.perm (insert i S) j
  let τ := C.perm S j * C.perm (insert j S) i
  have hh := C.interchange (R.common Δ)
    (fun _ _ _ _ h e => h (congrArg Prod.snd e)) hs hi hj hij
  change (B0062.hammingDist (σ * τ⁻¹) 1 : ℝ) ≤ _ at hh
  rw [← B0062.hammingDist_mul_right τ, inv_mul_cancel_right, one_mul,
    B0062.hammingDist_comm] at hh
  exact (Nat.cast_le.mpr (B0062.rank_pmat_sub_le (k := k) τ σ)).trans hh

theorem matrixReading_distance {l r : List (Fin Δ.val.cells)}
    (hl : Δ.val.CellOrder ∅ l) (hr : Δ.val.CellOrder ∅ r) :
    rankDistance (R.matrixReading ρ Δ l) (R.matrixReading ρ Δ r) ≤
      ((Δ.val.cells * (Δ.val.cells - 1) / 2 : ℕ) : ℝ) *
      (interchangeError Δ.val M D + ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D +
        interchangeError Δ.val M D)) := by
  unfold matrixReading
  dsimp only
  rw [rankDistance_mul_right, rankDistance_mul_right, rankDistance_mul_left]
  have hL : IsInvariantLength (matrixLength (k := k) (n := D)) :=
    isInvariantLength_matrix (MonoidHom.id _)
  have he := hl.estimate (R.matrixStep ρ Δ) hr Δ.val.isCut_empty hL
    (ε := interchangeError Δ.val M D + ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D +
      interchangeError Δ.val M D)) (by unfold interchangeError; positivity)
    (fun _ hs _ _ hi hj hij => by
      rw [matrixLength_mul_inv]
      exact R.matrixStep_interchange ρ Δ hs hi hj hij)
  rw [matrixLength_mul_inv, show r.length = Δ.val.cells by simpa using hr.length] at he
  exact he

end

end B0190.Statements.Diagram.FiniteReadings
