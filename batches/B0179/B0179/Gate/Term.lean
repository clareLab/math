module

public import B0179.Gate.Addition

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula RankProfile

universe u

inductive RingExpr (ι : Type) where
  | var (i : ι)
  | one
  | zero
  | neg (t : RingExpr ι)
  | add (s t : RingExpr ι)
  | mul (s t : RingExpr ι)
  deriving DecidableEq

namespace RingExpr

variable {ι : Type}

def eval {S : Type*} [Ring S] (v : ι → S) : RingExpr ι → S
  | var i => v i
  | one => 1
  | zero => 0
  | neg t => -eval v t
  | add s t => eval v s + eval v t
  | mul s t => eval v s * eval v t

variable [DecidableEq ι]

def subterms : RingExpr ι → Finset (RingExpr ι)
  | var i => {var i}
  | one => {one}
  | zero => {zero}
  | neg t => insert (neg t) (subterms t)
  | add s t => insert (add s t) (subterms s ∪ subterms t)
  | mul s t => insert (mul s t) (subterms s ∪ subterms t)

theorem mem_subterms_self (t : RingExpr ι) : t ∈ subterms t := by
  cases t <;> simp [subterms]

theorem subterms_subset {s t : RingExpr ι} (h : s ∈ subterms t) : subterms s ⊆ subterms t := by
  induction t with
  | var i | one | zero =>
    simp only [subterms, Finset.mem_singleton] at h
    rw [h]
  | neg t ih =>
    simp only [subterms, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | add a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (iha h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | mul a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (iha h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

end RingExpr

namespace TermSystem

open RingExpr

variable {ι : Type} [DecidableEq ι] {k : ℕ} (E : Fin k → RingExpr ι × RingExpr ι)

def support : Finset (RingExpr ι) :=
  {one, zero} ∪ Finset.univ.biUnion fun j => subterms (E j).1 ∪ subterms (E j).2

theorem one_mem_support : (one : RingExpr ι) ∈ support E := by simp [support]

theorem zero_mem_support : (zero : RingExpr ι) ∈ support E := by simp [support]

theorem left_mem_support (j : Fin k) : (E j).1 ∈ support E := by
  simp only [support, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact Or.inr ⟨j, Or.inl (mem_subterms_self _)⟩

theorem right_mem_support (j : Fin k) : (E j).2 ∈ support E := by
  simp only [support, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact Or.inr ⟨j, Or.inr (mem_subterms_self _)⟩

theorem mem_support_of_subterm {s t : RingExpr ι} (ht : t ∈ support E) (hs : s ∈ subterms t) :
    s ∈ support E := by
  simp only [support, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at ht ⊢
  rcases ht with (rfl | rfl) | ⟨j, hj | hj⟩
  · simp only [subterms, Finset.mem_singleton] at hs
    exact Or.inl (Or.inl hs)
  · simp only [subterms, Finset.mem_singleton] at hs
    exact Or.inl (Or.inr hs)
  · exact Or.inr ⟨j, Or.inl (subterms_subset hj hs)⟩
  · exact Or.inr ⟨j, Or.inr (subterms_subset hj hs)⟩

abbrev names : ℕ := (support E).card

def index : support E ≃ Fin (names E) := (support E).equivFin

def name (t : RingExpr ι) : Fin (names E) :=
  if h : t ∈ support E then index E ⟨t, h⟩ else index E ⟨one, one_mem_support E⟩

theorem name_eq {t : RingExpr ι} (h : t ∈ support E) : name E t = index E ⟨t, h⟩ :=
  by simp only [name, h, ↓reduceDIte]

def mulGateOf : RingExpr ι → Fin (names E) × Fin (names E) × Fin (names E)
  | RingExpr.mul s t => (name E t, name E s, name E (RingExpr.mul s t))
  | _ => (name E one, name E one, name E one)

def addGateOf : RingExpr ι → Fin (names E) × Fin (names E) × Fin (names E)
  | RingExpr.add s t => (name E s, name E t, name E (RingExpr.add s t))
  | RingExpr.neg s => (name E s, name E (RingExpr.neg s), name E zero)
  | _ => (name E zero, name E zero, name E zero)

abbrev circuit : Circuit where
  names := names E
  one := name E one
  mulGates := names E + k
  mulGate := Fin.addCases (fun i => mulGateOf E ((index E).symm i).1)
    fun j => (name E (E j).1, name E one, name E (E j).2)
  addGates := names E
  addGate i := addGateOf E ((index E).symm i).1

variable {R : Type u} [Ring R] {n : ℕ} (v : ι → RM R n n)

def assignment : Fin (names E) → RM R n n := fun i => eval v ((index E).symm i).1

theorem assignment_name {t : RingExpr ι} (h : t ∈ support E) :
    assignment E v (name E t) = eval v t := by
  rw [assignment, name_eq E h, Equiv.symm_apply_apply]

theorem rank_mulGateOf (r : SylvesterRank R) {t : RingExpr ι} (h : t ∈ support E) :
    r.rank (assignment E v (mulGateOf E t).2.2 -
      assignment E v (mulGateOf E t).2.1 * assignment E v (mulGateOf E t).1) = 0 := by
  have h₁ := one_mem_support E
  cases t with
  | mul s t =>
    have hs := mem_support_of_subterm E h (s := s) (by simp [subterms, mem_subterms_self])
    have ht := mem_support_of_subterm E h (by simp [subterms, mem_subterms_self] :
      t ∈ subterms (mul s t))
    simp only [mulGateOf, assignment_name E v h, assignment_name E v hs, assignment_name E v ht,
      eval, sub_self, r.rank_zero]
  | _ => simp only [mulGateOf, assignment_name E v h₁, eval, mul_one, sub_self, r.rank_zero]

theorem rank_addGateOf (r : SylvesterRank R) {t : RingExpr ι} (h : t ∈ support E) :
    r.rank (assignment E v (addGateOf E t).2.2 - assignment E v (addGateOf E t).1 -
      assignment E v (addGateOf E t).2.1) = 0 := by
  have h₀ := zero_mem_support E
  cases t with
  | add s t =>
    have hs := mem_support_of_subterm E h (s := s) (by simp [subterms, mem_subterms_self])
    have ht := mem_support_of_subterm E h (by simp [subterms, mem_subterms_self] :
      t ∈ subterms (add s t))
    simp only [addGateOf, assignment_name E v h, assignment_name E v hs, assignment_name E v ht,
      eval, sub_sub, sub_self, r.rank_zero]
  | neg s =>
    have hs := mem_support_of_subterm E h (s := s) (by simp [subterms, mem_subterms_self])
    simp only [addGateOf, assignment_name E v h, assignment_name E v hs,
      assignment_name E v h₀, eval, zero_sub, sub_neg_eq_add, neg_add_cancel, r.rank_zero]
  | _ => simp only [addGateOf, assignment_name E v h₀, eval, sub_self, r.rank_zero]

theorem evaluate_defect (r : SylvesterRank R) :
    evaluate (circuit E).defect
      (profile r ((circuit E).matrixConfiguration (assignment E v))) =
      ∑ j, r.rank (eval v (E j).2 - eval v (E j).1) := by
  have hx : assignment E v (circuit E).one = 1 := by
    rw [show (circuit E).one = name E one from rfl, assignment_name E v (one_mem_support E)]
    rfl
  rw [Circuit.evaluate_defect _ _ r hx]
  have h₁ : ∀ i : Fin (names E), r.rank (assignment E v ((circuit E).addGate i).2.2 -
      assignment E v ((circuit E).addGate i).1 - assignment E v ((circuit E).addGate i).2.1) =
        0 := fun i => rank_addGateOf E v r ((index E).symm i).2
  have h₂ : ∀ i : Fin (names E), r.rank (assignment E v (mulGateOf E ((index E).symm i).1).2.2 -
      assignment E v (mulGateOf E ((index E).symm i).1).2.1 *
        assignment E v (mulGateOf E ((index E).symm i).1).1) = 0 :=
    fun i => rank_mulGateOf E v r ((index E).symm i).2
  rw [Finset.sum_eq_zero fun i _ => h₁ i, add_zero]
  change ∑ g : Fin (names E + k), _ = _
  rw [Fin.sum_univ_add]
  simp only [circuit, Fin.addCases_left, Fin.addCases_right, h₂, Finset.sum_const_zero,
    zero_add, assignment_name E v (left_mem_support E _),
    assignment_name E v (right_mem_support E _), assignment_name E v (one_mem_support E), eval,
    one_mul]

theorem evaluate_rankForm (r : SylvesterRank R) {t : RingExpr ι} (h : t ∈ support E) :
    evaluate ((circuit E).rankForm (name E t))
      (profile r ((circuit E).matrixConfiguration (assignment E v))) = r.rank (eval v t) := by
  rw [Circuit.evaluate_rankForm, assignment_name E v h]

end TermSystem

end B0179
