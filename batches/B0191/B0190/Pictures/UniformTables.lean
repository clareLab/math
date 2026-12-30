module

public import B0190.Pictures.LevelShift
public import B0190.Pictures.PermutationBlocks

@[expose] public section

namespace B0190.Statements.Diagram.PermutationBlocks

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {L : Diagram P G a a} {z : L.Edge → ℕ}
  {F : ∀ x, Finset (G x)} {ε : ℝ} (B : L.PermutationBlocks z F ε)
  [Inhabited L.EdgeColour] (r : P.Name) (Z W : Type*) [Fintype Z] [Fintype W]

abbrev inputSpace := ruleSpace B.Carrier Z (P.lhs r).length

abbrev outputSpace := ruleSpace B.Carrier W (P.rhs r).length

def auxiliaryDimension (M : ℕ) :=
  levelDimension (Nat.card (B.inputSpace r Z)) (Nat.card (B.outputSpace r W)) M

abbrev inputLevel (M : ℕ) (j : Fin (M + 1)) :=
  B.inputSpace r Z × Fin (B.auxiliaryDimension r Z W M j)

abbrev outputLevel (M : ℕ) (j : Fin (M + 1)) :=
  B.outputSpace r W × Fin (B.auxiliaryDimension r Z W M j)

omit [Inhabited L.EdgeColour] in
theorem exists_table_size [Nonempty Z] [Nonempty W] [Nonempty L.Edge] (M : ℕ) :
    ∃ D : ℕ, 0 < D ∧ (∀ j, (M + 1) * Fintype.card (B.inputLevel r Z W M j) ∣ D) ∧
      ∀ j, (M + 1) * Fintype.card (B.outputLevel r Z W M j) ∣ D := by
  let : Nonempty (Fin B.size) := ⟨⟨0, B.pos⟩⟩
  let d := B.auxiliaryDimension r Z W M
  have hd (j : Fin (M + 1)) : 0 < d j := levelDimension_pos Nat.card_pos Nat.card_pos M j
  let : ∀ j : Fin (M + 1), Nonempty (Fin (d j)) := fun j => ⟨⟨0, hd j⟩⟩
  let f := fun j => (M + 1) * Fintype.card (B.inputLevel r Z W M j)
  let g := fun j => (M + 1) * Fintype.card (B.outputLevel r Z W M j)
  refine ⟨(∏ j, f j) * ∏ j, g j, ?_, ?_, ?_⟩
  · have hf (j) : 0 < f j := Nat.mul_pos (Nat.succ_pos _) Fintype.card_pos
    have hg (j) : 0 < g j := Nat.mul_pos (Nat.succ_pos _) Fintype.card_pos
    exact Nat.mul_pos (Finset.prod_pos fun i _ => hf i) (Finset.prod_pos fun i _ => hg i)
  · exact fun j => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem f (Finset.mem_univ j)) _
  · exact fun j => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem g (Finset.mem_univ j)) _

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
  choose t ht using fun j : Fin M => B.exists_table hn h hz r Z W j.isLt
  refine ⟨t, ht, fun D ha hb => ?_⟩
  obtain ⟨e, he, hi⟩ := exists_level_shift (B.inputLevel r Z W M) (B.outputLevel r Z W M)
    t ha hb
  exact ⟨e, he, hi, card_level _ _ ha, card_level _ _ hb⟩

end

end B0190.Statements.Diagram.PermutationBlocks
