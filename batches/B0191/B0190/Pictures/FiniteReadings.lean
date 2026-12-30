module

public import B0190.Pictures.Preservation

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] {M N D : ℕ}

def ruleNames (E : Finset (Diagram P G a a)) : Finset P.Name :=
  E.biUnion fun Δ => Finset.univ.image fun i => (Δ.rule i).1

def factorIndex (E : Finset (Diagram P G a a)) (Δ : E) (i : Fin Δ.val.cells) (t : Fin N) :
    ↥(ruleNames E) × Fin N :=
  (⟨(Δ.val.rule i).1, Finset.mem_biUnion.mpr
    ⟨Δ.val, Δ.property, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩, t)

def factorDimension (E : Finset (Diagram P G a a)) (V : Type) (N M : ℕ)
    (k : ↥(ruleNames E) × Fin N) : Fin (M + 1) → ℕ :=
  ruleDimension P V N M k.1.val

abbrev CutIndex (E : Finset (Diagram P G a a)) := Σ Δ : E, Finset (Fin Δ.val.cells)

def cutSpace (E : Finset (Diagram P G a a)) (V : Type) (N : ℕ) :
    Option (CutIndex E) → Type
  | none => Fin a.length → V × Fin N
  | some ⟨Δ, S⟩ => Assignments Δ.val (V × Fin N) S

instance (E : Finset (Diagram P G a a)) (N : ℕ) (c : Option (CutIndex E)) :
    Fintype (cutSpace E V N c) := by
  obtain _ | ⟨Δ, S⟩ := c
  · exact inferInstanceAs (Fintype (Fin a.length → V × Fin N))
  · exact inferInstanceAs (Fintype (Assignments Δ.val (V × Fin N) S))

instance [Nonempty V] [NeZero N] (E : Finset (Diagram P G a a)) (c : Option (CutIndex E)) :
    Nonempty (cutSpace E V N c) := by
  obtain _ | ⟨Δ, S⟩ := c
  · exact inferInstanceAs (Nonempty (Fin a.length → V × Fin N))
  · exact inferInstanceAs (Nonempty (Assignments Δ.val (V × Fin N) S))

def CommonSize {I W : Type*} [Fintype I] [Fintype W] (d : I → Fin (M + 1) → ℕ) (D : ℕ) :=
  IsCommonMultiple W (LevelFibre d) D

def configurationIndex {I W : Type*} [Fintype I] [Fintype W] [Nonempty W]
    (d : I → Fin (M + 1) → ℕ) (h : CommonSize (W := W) d D) : Configurations d W D ≃ Fin D :=
  Fintype.equivFinOfCardEq (card_configurations d W h)

structure FiniteReadings (E : Finset (Diagram P G a a)) (A : RuleModel P V N M)
    (p : ((x : α) × G x) → Equiv.Perm V) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (D : ℕ) where
  common : ∀ (Δ : E) S, CommonSize (W := Assignments Δ.val (V × Fin N) S)
    (factorDimension E V N M) D
  boundary : Configurations (factorDimension E V N M) (Fin a.length → V × Fin N) D ≃ Fin D
  cuts : ∀ Δ : E, CutPermutations
    (cellModel A hn p Δ.val (factorDimension E V N M) (factorIndex E Δ) (fun _ _ => rfl)) D

namespace FiniteReadings

variable [Nonempty V] [NeZero N] {E : Finset (Diagram P G a a)} {A : RuleModel P V N M}
  {p : ((x : α) × G x) → Equiv.Perm V} {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}

theorem exists_readings (E : Finset (Diagram P G a a)) (A : RuleModel P V N M)
    (p : ((x : α) × G x) → Equiv.Perm V) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) :
    ∃ D : ℕ, 0 < D ∧ Nonempty (FiniteReadings E A p hn D) := by
  let d := factorDimension E V N M
  obtain ⟨D, hp, hd⟩ := exists_configuration_size (M := M) d (cutSpace E V N)
    (fun k j => ruleDimension_pos k.1.val j)
  have he : CommonSize (W := Fin a.length → V × Fin N) d D := hd none
  have hh (Δ : E) (S) :
      CommonSize (W := Assignments Δ.val (V × Fin N) S) d D :=
    hd (some ⟨Δ, S⟩)
  refine ⟨D, hp, ⟨hh, configurationIndex d he, fun Δ => ?_⟩⟩
  exact Classical.choice (CutPermutations.exists_permutations
    (cellModel A hn p Δ.val d (factorIndex E Δ) (fun _ _ => rfl)) (hh Δ))

variable (R : FiniteReadings E A p hn D)

def evaluate (Δ : E) (l : List (Fin Δ.val.cells)) : Equiv.Perm (Fin D) :=
  (R.cuts Δ).reading
    (fun s => Equiv.prodCongr (p (Δ.val.label s)) (Equiv.refl (Fin N))) R.boundary l

theorem order_bound (Δ : E) {l r : List (Fin Δ.val.cells)}
    (hl : Δ.val.CellOrder ∅ l) (hr : Δ.val.CellOrder ∅ r) :
    (B0062.hammingDist (R.evaluate Δ l) (R.evaluate Δ r) : ℝ) ≤
      ((Δ.val.cells * (Δ.val.cells - 1) / 2 : ℕ) : ℝ) *
        ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D) := by
  exact (R.cuts Δ).hammingDist_reading _ R.boundary (R.common Δ)
    (fun _ _ _ _ h e => h (congrArg Prod.snd e)) hl hr

end FiniteReadings

end

end B0190.Statements.Diagram
