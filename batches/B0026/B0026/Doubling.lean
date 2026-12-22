module

public import B0026.Families
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0026

open Finset

variable {X : Type*}

def extraBlock (σ : Bool → Bool) : Bool := xor (σ false) (σ true)

def IsSelector (σ : Bool → Bool) (c : Bool → Bool → Finset X) : Prop :=
  (∀ i, (c i (σ i)).Nonempty) ∧ c (!extraBlock σ) (!σ (!extraBlock σ)) = ∅

theorem isSelector_unique {σ τ : Bool → Bool} {c : Bool → Bool → Finset X}
    (hσ : IsSelector σ c) (hτ : IsSelector τ c) : σ = τ := by
  obtain ⟨hσ₁, hσ₂⟩ := hσ
  obtain ⟨hτ₁, hτ₂⟩ := hτ
  have a₀ := hσ₁ false
  have a₁ := hσ₁ true
  have b₀ := hτ₁ false
  have b₁ := hτ₁ true
  unfold extraBlock at hσ₂ hτ₂
  funext i
  cases h₀ : σ false <;> cases h₁ : σ true <;> cases h₂ : τ false <;> cases h₃ : τ true <;>
    cases i <;> simp_all

theorem isSelector_of {σ : Bool → Bool} {c : Bool → Bool → Finset X}
    (h₀ : (c false (σ false)).Nonempty) (h₁ : (c true (σ true)).Nonempty)
    (hz : c (!extraBlock σ) (!σ (!extraBlock σ)) = ∅) : IsSelector σ c :=
  ⟨fun i => by cases i <;> assumption, hz⟩

theorem exists_isSelector_or_nonempty {c : Bool → Bool → Finset X} (hc : RowsNonempty c) :
    (∃ σ, IsSelector σ c) ∨ ∀ i j, (c i j).Nonempty := by
  have k₀ := hc false
  have k₁ := hc true
  simp only [Bool.exists_bool] at k₀ k₁
  rcases (c false false).eq_empty_or_nonempty with e₀₀ | n₀₀ <;>
  rcases (c false true).eq_empty_or_nonempty with e₀₁ | n₀₁ <;>
  rcases (c true false).eq_empty_or_nonempty with e₁₀ | n₁₀ <;>
  rcases (c true true).eq_empty_or_nonempty with e₁₁ | n₁₁ <;>
  first
  | (exfalso; simp_all; done)
  | (right; intro i j; cases i <;> cases j <;> assumption)
  | (left; refine ⟨fun i => cond i false false, isSelector_of ?_ ?_ ?_⟩ <;> simp [extraBlock] <;>
      assumption)
  | (left; refine ⟨fun i => cond i false true, isSelector_of ?_ ?_ ?_⟩ <;> simp [extraBlock] <;>
      assumption)
  | (left; refine ⟨fun i => cond i true false, isSelector_of ?_ ?_ ?_⟩ <;> simp [extraBlock] <;>
      assumption)
  | (left; refine ⟨fun i => cond i true true, isSelector_of ?_ ?_ ?_⟩ <;> simp [extraBlock] <;>
      assumption)

theorem not_isSelector {σ : Bool → Bool} {c : Bool → Bool → Finset X}
    (h : ∀ i j, (c i j).Nonempty) : ¬ IsSelector σ c := fun hσ =>
  (h _ _).ne_empty hσ.2

def selected (σ : Bool → Bool) (c : Bool → Bool → Finset X) : Bool → Finset X := fun i => c i (σ i)

def column (j : Bool) (c : Bool → Bool → Finset X) : Bool → Finset X := fun i => c i j

theorem allNonempty_selected {σ : Bool → Bool} {c : Bool → Bool → Finset X} (h : IsSelector σ c) :
    AllNonempty (selected σ c) := h.1

theorem allNonempty_column {c : Bool → Bool → Finset X} (h : ∀ i j, (c i j).Nonempty) (j : Bool) :
    AllNonempty (column j c) := fun i => h i j

theorem eq_of_ne_of_ne {σ : Bool → Bool} {i j : Bool} (hj : j ≠ σ i) (hi : i ≠ extraBlock σ) :
    i = !extraBlock σ ∧ j = !σ (!extraBlock σ) := by
  have e : i = !extraBlock σ := by
    revert hi
    cases i <;> cases extraBlock σ <;> simp
  refine ⟨e, ?_⟩
  rw [← e]
  revert hj
  cases j <;> cases σ i <;> simp

variable [Fintype X] {d : ℕ}

namespace IntervalPartition

variable (C : FamPartition Bool X d)

def botSel (σ : Bool → Bool) (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  fun i j => if j = σ i then C.bot (selected σ c) i else ∅

def topSel (σ : Bool → Bool) (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  fun i j => if j = σ i then C.top (selected σ c) i else if i = extraBlock σ then univ else ∅

def botAll (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  fun i j => C.bot (column j c) i

def topAll (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  fun i j => C.top (column j c) i

open Classical in
noncomputable def botDouble (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  if h : ∃ σ, IsSelector σ c then C.botSel h.choose c else C.botAll c

open Classical in
noncomputable def topDouble (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  if h : ∃ σ, IsSelector σ c then C.topSel h.choose c else C.topAll c

variable {C}

omit [Fintype X] in
theorem botDouble_sel {σ : Bool → Bool} {c : Bool → Bool → Finset X} (hσ : IsSelector σ c) :
    C.botDouble c = C.botSel σ c := by
  have h : ∃ σ, IsSelector σ c := ⟨σ, hσ⟩
  rw [botDouble, dite_eq_left h, isSelector_unique h.choose_spec hσ]

theorem topDouble_sel {σ : Bool → Bool} {c : Bool → Bool → Finset X} (hσ : IsSelector σ c) :
    C.topDouble c = C.topSel σ c := by
  have h : ∃ σ, IsSelector σ c := ⟨σ, hσ⟩
  rw [topDouble, dite_eq_left h, isSelector_unique h.choose_spec hσ]

omit [Fintype X] in
theorem botDouble_all {c : Bool → Bool → Finset X} (h : ∀ i j, (c i j).Nonempty) :
    C.botDouble c = C.botAll c := by
  rw [botDouble, dite_eq_right]
  rintro ⟨σ, hσ⟩
  exact not_isSelector h hσ

theorem topDouble_all {c : Bool → Bool → Finset X} (h : ∀ i j, (c i j).Nonempty) :
    C.topDouble c = C.topAll c := by
  rw [topDouble, dite_eq_right]
  rintro ⟨σ, hσ⟩
  exact not_isSelector h hσ

theorem partsSize_topSel (σ : Bool → Bool) (c : Bool → Bool → Finset X) :
    partsSize (C.topSel σ c) = total (C.top (selected σ c)) + Fintype.card X := by
  simp only [partsSize, total, topSel, Fintype.sum_bool, extraBlock]
  obtain h₀ | h₀ := Bool.eq_false_or_eq_true (σ false) <;>
  obtain h₁ | h₁ := Bool.eq_false_or_eq_true (σ true) <;> simp [h₀, h₁] <;> omega

omit [Fintype X] in
theorem partsSize_topAll (c : Bool → Bool → Finset X) :
    partsSize (C.topAll c) = total (C.top (column false c)) + total (C.top (column true c)) := by
  simp only [partsSize, total, topAll]
  rw [sum_comm]
  simp only [Fintype.sum_bool]
  ring

variable (C)

noncomputable def double (h : Fintype.card X ≤ d) :
    IntervalPartition (α := Bool → Bool → Finset X) RowsNonempty partsSize
      (d + Fintype.card X) where
  bot := C.botDouble
  top := C.topDouble
  full_bot c hc := by
    rcases exists_isSelector_or_nonempty hc with ⟨σ, hσ⟩ | hall
    · rw [botDouble_sel hσ]
      intro i
      refine ⟨σ i, ?_⟩
      simp only [botSel]
      exact C.full_bot _ (allNonempty_selected hσ) i
    · rw [botDouble_all hall]
      intro i
      exact ⟨false, C.full_bot _ (allNonempty_column hall false) i⟩
  bot_le c hc := by
    rcases exists_isSelector_or_nonempty hc with ⟨σ, hσ⟩ | hall
    · rw [botDouble_sel hσ]
      intro i j
      simp only [botSel]
      split_ifs with hj
      · subst hj
        exact C.bot_le _ (allNonempty_selected hσ) i
      · exact empty_subset _
    · rw [botDouble_all hall]
      intro i j
      exact C.bot_le _ (allNonempty_column hall j) i
  le_top c hc := by
    rcases exists_isSelector_or_nonempty hc with ⟨σ, hσ⟩ | hall
    · rw [topDouble_sel hσ]
      intro i j
      simp only [topSel]
      split_ifs with hj hi
      · subst hj
        exact C.le_top _ (allNonempty_selected hσ) i
      · exact subset_univ _
      · obtain ⟨rfl, rfl⟩ := eq_of_ne_of_ne hj hi
        rw [hσ.2]
    · rw [topDouble_all hall]
      intro i j
      exact C.le_top _ (allNonempty_column hall j) i
  uniform c t hc h₁ h₂ := by
    rcases exists_isSelector_or_nonempty hc with ⟨σ, hσ⟩ | hall
    · rw [botDouble_sel hσ] at h₁ ⊢
      rw [topDouble_sel hσ] at h₂ ⊢
      have k₁ : C.bot (selected σ c) ≤ selected σ t := fun i => by
        have := h₁ i (σ i)
        simp only [botSel] at this
        exact this
      have k₂ : selected σ t ≤ C.top (selected σ c) := fun i => by
        have := h₂ i (σ i)
        simp only [topSel] at this
        exact this
      have ht : IsSelector σ t := by
        refine ⟨fun i => (C.full_bot _ (allNonempty_selected hσ) i).mono (k₁ i), ?_⟩
        have := h₂ (!extraBlock σ) (!σ (!extraBlock σ))
        simp only [topSel] at this
        rw [ite_eq_right (by cases σ (!extraBlock σ) <;> simp),
          ite_eq_right (by cases extraBlock σ <;> simp)] at this
        exact subset_empty.1 this
      obtain ⟨e₁, e₂⟩ := C.uniform _ _ (allNonempty_selected hσ) k₁ k₂
      rw [botDouble_sel ht, topDouble_sel ht]
      exact ⟨by unfold botSel; rw [e₁], by unfold topSel; rw [e₂]⟩
    · rw [botDouble_all hall] at h₁ ⊢
      rw [topDouble_all hall] at h₂ ⊢
      have ht : ∀ i j, (t i j).Nonempty := fun i j =>
        (C.full_bot _ (allNonempty_column hall j) i).mono (h₁ i j)
      rw [botDouble_all ht, topDouble_all ht]
      have e (j : Bool) := C.uniform _ (column j t) (allNonempty_column hall j)
        (fun i => h₁ i j) (fun i => h₂ i j)
      constructor
      · funext i j
        exact congrFun (e j).1 i
      · funext i j
        exact congrFun (e j).2 i
  le_size_top c hc := by
    rcases exists_isSelector_or_nonempty hc with ⟨σ, hσ⟩ | hall
    · rw [topDouble_sel hσ, partsSize_topSel]
      exact Nat.add_le_add_right (C.le_size_top _ (allNonempty_selected hσ)) _
    · rw [topDouble_all hall, partsSize_topAll]
      have := C.le_size_top _ (allNonempty_column hall false)
      have := C.le_size_top _ (allNonempty_column hall true)
      omega

end IntervalPartition

end B0026
