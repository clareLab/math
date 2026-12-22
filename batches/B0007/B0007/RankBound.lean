module

public import B0007.MinimalCore
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Field.Rat

@[expose] public section

namespace B0007
open Statements

private def lowDegreeSets (V : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (r + 1)).biUnion fun j => V.powersetCard j

variable {I : Type} (x : I → Assignment)

open scoped Classical in
private noncomputable def indicator (p : Prop) : ℚ := if p then 1 else 0

private noncomputable def row (s : Finset ℕ) (c : List Literal) (i : I) : ℚ :=
  indicator ((∀ t ∈ s, x i t = true) ∧ ¬ Holds c (x i))

private noncomputable def monomials (V : Finset ℕ) (r : ℕ) (s : ↥(lowDegreeSets V r)) : I → ℚ :=
  row x s.val []

private theorem row_mem (V : Finset ℕ) (r : ℕ) (c : List Literal) (s : Finset ℕ)
    (vars : ∀ l ∈ c, l.1 ∈ V) (sub : s ⊆ V) (degree : s.card + c.length ≤ r) :
    row x s c ∈ Submodule.span ℚ (Set.range (monomials x V r)) := by
  induction c generalizing s with
  | nil =>
    have h : s ∈ lowDegreeSets V r := Finset.mem_biUnion.mpr
      ⟨s.card, Finset.mem_range.mpr (by simp at degree; omega),
        Finset.mem_powersetCard.mpr ⟨sub, rfl⟩⟩
    exact Submodule.subset_span ⟨⟨s, h⟩, rfl⟩
  | cons l c ih =>
    obtain ⟨t, sign⟩ := l
    obtain ⟨ht, hc⟩ := List.forall_mem_cons.mp vars
    simp only [List.length_cons] at degree
    have mul := ih (insert t s) hc (Finset.insert_subset_iff.mpr ⟨ht, sub⟩)
      (by have := Finset.card_insert_le t s; omega)
    cases sign
    · have eq : row x s ((t, false) :: c) = row x (insert t s) c := by
        funext i
        cases e : x i t <;> simp [row, Holds, e]
      exact eq.symm ▸ mul
    · have eq : row x s ((t, true) :: c) = row x s c - row x (insert t s) c := by
        funext i
        cases e : x i t <;> simp [row, Holds, e] <;> simp [indicator]
      rw [eq]
      exact Submodule.sub_mem _ (ih s hc sub (by omega)) mul

theorem card_le_of_critical_assignments (V : Finset ℕ) (r : ℕ) (S : Finset (List Literal))
    (h : ∀ c ∈ S, c.length ≤ r ∧ ∀ l ∈ c, l.1 ∈ V)
    (witness : ∀ c ∈ S, ∃ a : Assignment, ¬ Holds c a ∧ ∀ c' ∈ S, c' ≠ c → Holds c' a) :
    S.card ≤ ∑ j ∈ Finset.range (r + 1), V.card.choose j := by
  classical
  let y (i : ↥S) := (witness i.val i.property).choose
  have full : Submodule.span ℚ (Set.range (monomials y V r)) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ (↥S)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have unit : (Pi.basisFun ℚ (↥S)) i = row y ∅ i.val := by
      funext j
      rw [Pi.basisFun_apply, Pi.single_apply]
      have spec : ¬ Holds j.val (y j) ∧ ∀ c ∈ S, c ≠ j.val → Holds c (y j) :=
        (witness j.val j.property).choose_spec
      by_cases e : j = i
      · subst j
        simp [row, spec.1, indicator]
      · have yes := spec.2 i.val i.property (fun e' => e (Subtype.ext e'.symm))
        simp [row, e, yes, indicator]
    rw [unit]
    exact row_mem y V r i.val ∅ (h i.val i.property).2 (Finset.empty_subset _)
      (by simpa using (h i.val i.property).1)
  have size := finrank_le_of_span_eq_top full
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
    size.trans ((Fintype.card_coe _).le.trans
      (Finset.card_biUnion_le.trans (by simp [Finset.card_powersetCard])))

end B0007
