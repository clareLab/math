module

public import B0190.Pictures.MatrixBlocks
public import B0190.Pictures.LevelShift

@[expose] public section

namespace B0190.Statements.Diagram.MatrixBlocks

noncomputable section

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {L : Diagram P G a a} {z : L.Edge → ℕ}
  {F : ∀ x, Finset (G x)} {ε : ℝ} (B : L.MatrixBlocks k z F ε)

abbrev Carrier := L.matrixIndex B.size

def block (u : L.EdgeColour) : Set B.Carrier := Set.range (B.index u.1 u.2)

theorem block_card (u : L.EdgeColour) :
    Nat.card (B.block u) * L.matrixBase ^ z u.1 = Nat.card B.Carrier := by
  rw [block, Nat.card_range_of_injective (B.index u.1 u.2).injective, Nat.card_fin]
  exact B.card u.1

theorem block_disjoint (u v : L.EdgeColour) (x : B.Carrier)
    (hu : x ∈ B.block u) (hv : x ∈ B.block v) : u = v := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, he⟩ := hv
  exact B.disjoint _ _ _ _ i j he.symm

def boundarySet (u : Values L.cells L.EdgeColour) :=
  rectangle B.block (row u none a.length)

theorem boundary_card (u : Values L.cells L.EdgeColour) :
    Nat.card (B.boundarySet u) * L.matrixBase ^ (∑ i : Fin a.length, z (u none i).1) =
      Nat.card (Fin a.length → B.Carrier) :=
  rectangle_card B.block (fun t => z t.1) L.matrixBase B.block_card _

variable [Inhabited L.EdgeColour]

theorem boundary_disjoint (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L) :
    Disjoint (B.boundarySet L.initialColours) (B.boundarySet L.finalColours) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    L.coloured.boundary hn h (rectangle_unique B.block B.block_disjoint hx hy)

variable (r : P.Name) (Z W : Type*) [Fintype Z] [Fintype W]

def prescribedSet (b : Bool) (i : L.Occurrence r) :=
  rectangle B.block (L.sideRow L.initialColours L.finalColours r b i)

abbrev inputSpace := ruleSpace B.Carrier Z (P.lhs r).length

abbrev outputSpace := ruleSpace B.Carrier W (P.rhs r).length

def auxiliaryDimension (M : ℕ) :=
  levelDimension (Nat.card (B.inputSpace r Z)) (Nat.card (B.outputSpace r W)) M

abbrev inputLevel (M : ℕ) (j : Fin (M + 1)) :=
  B.inputSpace r Z × Fin (B.auxiliaryDimension r Z W M j)

abbrev outputLevel (M : ℕ) (j : Fin (M + 1)) :=
  B.outputSpace r W × Fin (B.auxiliaryDimension r Z W M j)

theorem exists_uniform_table [Nonempty W]
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    (hz : ∀ i, incidentSum (fun s => s.val.1) z i =
      incidentSum (fun s => (L.edge s).val.1) z i)
    (M : ℕ) :
    let X := B.inputLevel r Z W M
    let Y := B.outputLevel r Z W M
    ∃ t : ∀ j : Fin M, X j.castSucc ≃ Y j.succ,
      (∀ j i p, (t j p).1.1 ∈ B.prescribedSet r false i ↔ p.1.1 ∈ B.prescribedSet r true i) ∧
      ∀ D, (∀ j, (M + 1) * Fintype.card (X j) ∣ D) →
        (∀ j, (M + 1) * Fintype.card (Y j) ∣ D) →
        ∃ e : LevelSpace X D ≃ LevelSpace Y D,
          RespectsLevels X Y t e ∧ RespectsInverseLevels X Y t e ∧
          (M + 1) * (Finset.univ.filter fun p : LevelSpace X D =>
            p.1.1 = Fin.last M).card = D ∧
          (M + 1) * (Finset.univ.filter fun p : LevelSpace Y D => p.1.1 = 0).card = D := by
  have hw := edge_nonempty hn h
  let : Nonempty B.Carrier := ⟨(⟨0, Nat.add_pos_left B.pos _⟩, ⟨0, Fintype.card_pos⟩)⟩
  choose t ht using fun j : Fin M => L.coloured.rule_table hn h z hz B.block
    B.block_disjoint L.matrixBase B.block_card r Z W j.isLt
  refine ⟨t, ht, fun D ha hb => ?_⟩
  obtain ⟨e, he, hi⟩ := exists_level_shift (B.inputLevel r Z W M) (B.outputLevel r Z W M)
    t ha hb
  exact ⟨e, he, hi, card_level _ _ ha, card_level _ _ hb⟩

end

end B0190.Statements.Diagram.MatrixBlocks
