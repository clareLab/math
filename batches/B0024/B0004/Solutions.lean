import B0004.Statements.Basic

namespace B0004

open Finset Statements

section Solutions

variable {V : Type} [DecidableEq V]

lemma mem_vars_of {F : CNF V} {c : Clause V} (hc : c ∈ F) {l : Lit V} (hl : l ∈ c) :
    l.1 ∈ F.vars := mem_biUnion.2 ⟨c, hc, mem_image_of_mem _ hl⟩

lemma holds_congr (F : CNF V) {x y : V → Bool} (h : ∀ v ∈ F.vars, x v = y v) :
    F.Holds x ↔ F.Holds y :=
  forall₂_congr fun _ hc => exists_congr fun _ => and_congr_right fun hl => by
    rw [h _ (mem_vars_of hc hl)]

lemma beta_nonneg (F : CNF V) : 0 ≤ F.beta :=
  le_max_of_le_left (Real.iSup_nonneg fun _ => abs_nonneg _)

variable [Fintype V]

def Sol (F : CNF V) : Finset (V → Bool) := univ.filter F.Holds

lemma sat_iff_sol (F : CNF V) : F.Sat ↔ (Sol F).Nonempty := by
  simp [CNF.Sat, Sol, Finset.Nonempty]

lemma sum_sol (F : CNF V) (g : (F.vars → Bool) → ℝ) :
    ∑ y ∈ Sol F, g (fun i => y i) =
      (2 ^ Fintype.card {v // v ∉ F.vars} : ℝ) * ∑ x ∈ F.models, g x := by
  let e := Equiv.piEquivPiSubtypeProd (fun v => v ∈ F.vars) (fun _ => Bool)
  have key : ∀ y, F.Holds y ↔ (e y).1 ∈ F.models := fun y => by
    simpa [CNF.models] using holds_congr F fun v hv => by simp [CNF.ext, hv, e,
      Equiv.piEquivPiSubtypeProd]
  rw [Sol, sum_filter, ← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  simp [key, Equiv.piEquivPiSubtypeProd, e]

lemma card_sol (F : CNF V) :
    ((Sol F).card : ℝ) = (2 ^ Fintype.card {v // v ∉ F.vars} : ℝ) * F.models.card := by
  simpa using sum_sol F (fun _ => 1)

theorem beta_le (F : CNF V) {b : ℝ} (hb : 0 ≤ b)
    (h1 : ∀ i : V, |∑ y ∈ Sol F, sgn (y i)| ≤ b * (Sol F).card)
    (h2 : ∀ i j : V, i ≠ j → |∑ y ∈ Sol F, sgn (y i) * sgn (y j)| ≤ b * (Sol F).card) :
    F.beta ≤ b := by
  have hs : (0 : ℝ) < 2 ^ Fintype.card {v // v ∉ F.vars} := by positivity
  refine max_le (Real.iSup_le (fun i => ?_) hb) (Real.iSup_le (fun p => ?_) hb) <;>
    simp only [CNF.corr1, CNF.corr2] <;>
    rw [← mul_div_mul_left _ _ hs.ne', ← card_sol, abs_div, Nat.abs_cast] <;>
    refine div_le_of_le_mul₀ (by positivity) hb ?_
  · simpa [sum_sol F (fun x => sgn (x i))] using h1 i
  · simpa [sum_sol F (fun x => sgn (x p.1.1) * sgn (x p.1.2))] using
      h2 _ _ fun h => p.2 (Subtype.ext h)

end Solutions

end B0004
