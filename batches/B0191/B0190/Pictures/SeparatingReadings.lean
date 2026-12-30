module

public import B0190.Pictures.FiniteReadings
public import B0190.Pictures.Relabelling

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open PermutationBlocks B0062

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {M N D : ℕ}

def labelsOf (E : Finset (Diagram P G a a)) (x : α) : Finset (G x) :=
  (E.biUnion Diagram.labels).preimage (Sigma.mk x)
    (fun _ _ _ _ he => eq_of_heq (Sigma.mk.inj he).2)

omit [∀ x, Group (G x)] in
theorem mem_labelsOf {E : Finset (Diagram P G a a)} {Δ : Diagram P G a a} (h : Δ ∈ E)
    (s : Δ.Edge) : (Δ.label s).2 ∈ labelsOf E (Δ.label s).1 :=
  Finset.mem_preimage.mpr (Finset.mem_biUnion.mpr ⟨Δ, h, Δ.mem_labels s⟩)

def chosenOrder (Δ : Diagram P G a a) := (Δ.exists_cellOrder ∅).choose

omit [∀ x, Group (G x)] in
theorem cellOrder_chosen (Δ : Diagram P G a a) : Δ.CellOrder ∅ Δ.chosenOrder :=
  (Δ.exists_cellOrder ∅).choose_spec

namespace FiniteReadings

variable {E : Finset (Diagram P G a a)} {V : Type} [Fintype V] {A : RuleModel P V N M}
  {p : ((x : α) × G x) → Equiv.Perm V} {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  (R : FiniteReadings E A p hn D)

def permutation (Δ : Diagram P G a a) : Equiv.Perm (Fin D) :=
  if h : Δ ∈ E then R.evaluate ⟨Δ, h⟩ Δ.chosenOrder else 1

omit [∀ x, Group (G x)] in
theorem permutation_eq {Δ : Diagram P G a a} (h : Δ ∈ E) :
    R.permutation Δ = R.evaluate ⟨Δ, h⟩ Δ.chosenOrder := by
  simp [permutation, h]

omit [∀ x, Group (G x)] in
theorem permutation_bound [Nonempty V] [NeZero N] {Δ : Diagram P G a a} (h : Δ ∈ E)
    {l : List (Fin Δ.cells)} (hl : Δ.CellOrder ∅ l) :
    (hammingDist (R.permutation Δ) (R.evaluate ⟨Δ, h⟩ l) : ℝ) ≤
      ((Δ.cells * (Δ.cells - 1) / 2 : ℕ) : ℝ) *
        ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D) := by
  rw [R.permutation_eq h]
  exact R.order_bound ⟨Δ, h⟩ Δ.cellOrder_chosen hl

end FiniteReadings

theorem exists_separating_readings
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) {L : Diagram P G a a} (h : IsReducedLoop g L)
    (hs : ∀ c x, ReachableWord P g a c → x ∈ c → B0062.Statements.IsSofic (G x))
    (E : Finset (Diagram P G a a)) (hl : L ∈ E) :
    ∃ (z : L.Edge → ℕ) (n : ℕ), 0 < n ∧
      ∀ ε : ℝ, 0 < ε → ∀ N M : ℕ, 0 < N → 2 * L.cells * n ≤ M + 1 →
      ∃ (B : L.PermutationBlocks z (labelsOf E) ε) (A : RuleModel P B.Carrier N M)
        (D : ℕ) (R : FiniteReadings E A B.labelPermutation hn D),
        Nonempty B.Carrier ∧ 0 < D ∧ (fixCount (R.permutation L) : ℝ) ≤
          (1 - 1 / (2 * n : ℝ)) * D := by
  obtain ⟨z, hz, he⟩ := exists_edge_flow hn L
  refine ⟨z, boundaryDenominator L z, boundaryDenominator_pos hn h, ?_⟩
  intro ε hε N M hN hM
  let : NeZero N := ⟨hN.ne'⟩
  have hw := edge_nonempty hn h
  let : Inhabited L.EdgeColour := ⟨(Classical.choice hw, false)⟩
  obtain ⟨B⟩ := exists_permutationBlocks hn h hs z hz (labelsOf E) (mem_labelsOf hl) hε
  let : Nonempty (Fin B.size) := ⟨⟨0, B.pos⟩⟩
  obtain ⟨A, ha⟩ := B.exists_ruleModel (N := N) hn h he M
  obtain ⟨D, hp, ⟨R⟩⟩ := FiniteReadings.exists_readings E A B.labelPermutation hn
  refine ⟨B, A, D, R, inferInstance, hp, ?_⟩
  rw [R.permutation_eq hl]
  let Δ : E := ⟨L, hl⟩
  exact ha.separation hn (factorDimension E B.Carrier N M) (factorIndex E Δ)
    (fun _ _ => rfl) h (R.cuts Δ) R.boundary (R.common Δ) L.cellOrder_chosen hM

end

end B0190.Statements.Diagram
