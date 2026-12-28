module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {n : ℕ}

def bernoulliExpectation (p : Fin n → ℝ) : List (Fin n) → (Finset (Fin n) → ℝ) → ℝ
  | [], F => F ∅
  | x :: l, F => p x * bernoulliExpectation p l (fun B => F (insert x B)) +
      (1 - p x) * bernoulliExpectation p l F

theorem bernoulliExpectation_congr (p : Fin n → ℝ) (l : List (Fin n))
    {F G : Finset (Fin n) → ℝ} (h : ∀ B, B ⊆ l.toFinset → F B = G B) :
    bernoulliExpectation p l F = bernoulliExpectation p l G := by
  induction l generalizing F G with
  | nil => exact h ∅ (Finset.empty_subset _)
  | cons x l ih =>
    have hsub : l.toFinset ⊆ (x :: l).toFinset := by
      rw [List.toFinset_cons]
      exact Finset.subset_insert _ _
    have h1 : ∀ B, B ⊆ l.toFinset → F (insert x B) = G (insert x B) := fun B hB =>
      h _ (Finset.insert_subset (by simp) (hB.trans hsub))
    have h2 : ∀ B, B ⊆ l.toFinset → F B = G B := fun B hB => h B (hB.trans hsub)
    simp only [bernoulliExpectation]
    rw [ih h1, ih h2]

theorem bernoulliExpectation_const (p : Fin n → ℝ) (l : List (Fin n)) (c : ℝ) :
    bernoulliExpectation p l (fun _ => c) = c := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [bernoulliExpectation, ih]
    ring

theorem bernoulliExpectation_add (p : Fin n → ℝ) (l : List (Fin n))
    (F G : Finset (Fin n) → ℝ) :
    bernoulliExpectation p l (fun B => F B + G B) =
      bernoulliExpectation p l F + bernoulliExpectation p l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons x l ih =>
    simp only [bernoulliExpectation, ih]
    ring

theorem bernoulliExpectation_mul_left (p : Fin n → ℝ) (l : List (Fin n)) (c : ℝ)
    (F : Finset (Fin n) → ℝ) :
    bernoulliExpectation p l (fun B => c * F B) = c * bernoulliExpectation p l F := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    simp only [bernoulliExpectation, ih]
    ring

theorem bernoulliExpectation_sum {ι : Type} (p : Fin n → ℝ) (l : List (Fin n)) (s : Finset ι)
    (F : ι → Finset (Fin n) → ℝ) :
    bernoulliExpectation p l (fun B => ∑ a ∈ s, F a B) =
      ∑ a ∈ s, bernoulliExpectation p l (F a) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    simp only [bernoulliExpectation, ih]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem bernoulliExpectation_mono {p : Fin n → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (l : List (Fin n)) {F G : Finset (Fin n) → ℝ} (h : ∀ B, F B ≤ G B) :
    bernoulliExpectation p l F ≤ bernoulliExpectation p l G := by
  induction l generalizing F G with
  | nil => exact h ∅
  | cons x l ih =>
    simp only [bernoulliExpectation]
    have h1 : bernoulliExpectation p l (fun B => F (insert x B)) ≤
        bernoulliExpectation p l (fun B => G (insert x B)) := ih fun B => h _
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (hp x).1)
      (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.2 (hp x).2))

theorem bernoulliExpectation_ite_mem (p : Fin n → ℝ) {l : List (Fin n)} (hl : l.Nodup)
    {x : Fin n} (hx : x ∈ l) (F : Finset (Fin n) → ℝ) :
    bernoulliExpectation p l (fun B => if x ∈ B then F B else 0) =
      p x * bernoulliExpectation p l (fun B => F (insert x B)) := by
  induction l generalizing F with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.nodup_cons] at hl
    simp only [bernoulliExpectation]
    by_cases hxy : x = y
    · subst hxy
      have h0 : bernoulliExpectation p l (fun B => if x ∈ B then F B else 0) = 0 := by
        rw [bernoulliExpectation_congr p l (G := fun _ => 0) fun B hB =>
          ite_eq_right fun hxB => hl.1 (List.mem_toFinset.1 (hB hxB)), bernoulliExpectation_const]
      simp only [Finset.mem_insert_self, ↓reduceIte, Finset.insert_idem, h0]
      ring
    · have hxl : x ∈ l := (List.mem_cons.1 hx).resolve_left hxy
      simp only [Finset.mem_insert, hxy, false_or]
      rw [ih hl.2 hxl, ih hl.2 hxl]
      have e : (fun B => F (insert y (insert x B))) = (fun B => F (insert x (insert y B))) :=
        funext fun B => by rw [Finset.insert_comm]
      rw [e]
      ring

theorem bernoulliExpectation_ite_subset (p : Fin n → ℝ) {l : List (Fin n)} (hl : l.Nodup)
    {V : Finset (Fin n)} (hV : V ⊆ l.toFinset) (F : Finset (Fin n) → ℝ) :
    bernoulliExpectation p l (fun B => if V ⊆ B then F B else 0) =
      (∏ x ∈ V, p x) * bernoulliExpectation p l (fun B => F (B ∪ V)) := by
  induction V using Finset.induction_on generalizing F with
  | empty => simp
  | @insert x V hxV ih =>
    have hx : x ∈ l := List.mem_toFinset.1 (hV (Finset.mem_insert_self x V))
    have hV' : V ⊆ l.toFinset := (Finset.subset_insert x V).trans hV
    have e : (fun B => if insert x V ⊆ B then F B else 0) =
        (fun B => if x ∈ B then (if V ⊆ B then F B else 0) else 0) := funext fun B => by
      by_cases h1 : x ∈ B <;> by_cases h2 : V ⊆ B <;> simp [Finset.insert_subset_iff, h1, h2]
    have e2 : (fun B => if V ⊆ insert x B then F (insert x B) else 0) =
        (fun B => if V ⊆ B then F (insert x B) else 0) := funext fun B => by
      simp only [Finset.subset_insert_iff_of_notMem hxV]
    rw [e, bernoulliExpectation_ite_mem p hl hx, e2, ih hV' (fun B => F (insert x B)),
      Finset.prod_insert hxV]
    simp only [Finset.union_insert]
    ring

end

end B0167
