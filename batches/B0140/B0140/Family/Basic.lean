module

public import B0140.Statements.Main

@[expose] public section

namespace B0140

open B0047

section Terms

variable {L : Type}

theorem evalTerms_add (t s : Finset L → ℝ) (l : List (ℕ × Finset L)) :
    evalTerms (t + s) l = evalTerms t l + evalTerms s l := by
  induction l with
  | nil => simp [evalTerms]
  | cons e l ih =>
    simp only [evalTerms, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
    rw [ih]
    ring

theorem evalTerms_smul (c : ℝ) (t : Finset L → ℝ) (l : List (ℕ × Finset L)) :
    evalTerms (c • t) l = c * evalTerms t l := by
  induction l with
  | nil => simp [evalTerms]
  | cons e l ih =>
    simp only [evalTerms, List.map_cons, List.sum_cons, Pi.smul_apply, smul_eq_mul] at ih ⊢
    rw [ih]
    ring

theorem evalTerms_congr {t s : Finset L → ℝ} {l : List (ℕ × Finset L)}
    (h : ∀ e ∈ l, t e.2 = s e.2) : evalTerms t l = evalTerms s l :=
  congrArg List.sum (List.map_congr_left fun e he => by rw [h e he])

theorem evalTerms_one (l : List (ℕ × Finset L)) :
    evalTerms (fun _ => (1 : ℝ)) l = ((l.map Prod.fst).sum : ℕ) := by
  induction l with
  | nil => simp [evalTerms]
  | cons e l ih =>
    simp only [evalTerms, List.map_cons, List.sum_cons, mul_one] at ih ⊢
    rw [ih]
    push_cast
    ring

end Terms

theorem isLinearMap_familyF (k : ℕ) : IsLinearMap ℝ (familyF k) :=
  ⟨fun t s => by simp only [familyF, evalTerms_add]; ring,
    fun c t => by simp only [familyF, evalTerms_smul, smul_eq_mul]; ring⟩

theorem sum_familyLeft (k : ℕ) : ((familyLeft k).map Prod.fst).sum = 18 + 2 * (k / 2) := by
  simp only [familyLeft, List.map_append, List.sum_append, List.map_map, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil]
  simp only [Function.comp_def, List.map_const', List.sum_replicate, List.length_range,
    smul_eq_mul, mul_one]
  split_ifs <;> omega

theorem sum_familyRight (k : ℕ) : ((familyRight k).map Prod.fst).sum = 21 + 2 * (k / 2) := by
  simp only [familyRight, List.map_append, List.sum_append, List.map_map, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil]
  simp only [Function.comp_def, List.map_const', List.sum_replicate, List.length_range,
    smul_eq_mul, mul_one]
  split_ifs <;> omega

def fullGhzTable {L : Type} [Fintype L] [DecidableEq L] (X : Finset L) : ℝ :=
  if X.Nonempty ∧ Xᶜ.Nonempty then 1 else 0

theorem zero_not_mem_terms (k : ℕ) :
    ∀ e ∈ familyLeft k ++ familyRight k, (0 : Label k) ∉ e.2 := by
  simp only [familyLeft, familyRight, List.forall_mem_append, List.forall_mem_cons,
    List.forall_mem_map, List.mem_range, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  constructorm* _ ∧ _
  all_goals
    try intro s _
    simp [labelSet, familyA, familyB, familyZ, familyP]

theorem terms_nonempty (k : ℕ) :
    ∀ e ∈ familyLeft k ++ familyRight k, e.2.Nonempty := by
  simp only [familyLeft, familyRight, List.forall_mem_append, List.forall_mem_cons,
    List.forall_mem_map, List.mem_range, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  constructorm* _ ∧ _
  all_goals
    try intro s _
    first
    | (refine ⟨⟨4, by omega⟩, ?_⟩; simp [labelSet, familyA, familyB, familyZ, familyP]; done)
    | (refine ⟨⟨1, by omega⟩, ?_⟩; simp [labelSet, familyA, familyB]; done)
    | (refine ⟨⟨2, by omega⟩, ?_⟩; simp [labelSet, familyA, familyB]; done)
    | (refine ⟨⟨3, by omega⟩, ?_⟩; simp [labelSet, familyB])

theorem terms_proper (k : ℕ) :
    ∀ e ∈ familyLeft k ++ familyRight k, e.2.Nonempty ∧ e.2ᶜ.Nonempty :=
  fun e he => ⟨terms_nonempty k e he, ⟨0, Finset.mem_compl.mpr (zero_not_mem_terms k e he)⟩⟩

theorem familyF_fullGhzTable (k : ℕ) : familyF k fullGhzTable = -3 := by
  have h : ∀ l : List (ℕ × Finset (Label k)), (∀ e ∈ l, e.2.Nonempty ∧ e.2ᶜ.Nonempty) →
      evalTerms fullGhzTable l = ((l.map Prod.fst).sum : ℕ) := by
    intro l hl
    rw [← evalTerms_one]
    exact evalTerms_congr fun e he => by simp [fullGhzTable, hl e he]
  have hL := fun e he => terms_proper k e (List.mem_append_left (familyRight k) he)
  have hR := fun e he => terms_proper k e (List.mem_append_right (familyLeft k) he)
  rw [familyF, h _ hL, h _ hR, sum_familyLeft, sum_familyRight]
  push_cast
  ring

end B0140
