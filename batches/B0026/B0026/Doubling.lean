module

public import B0026.Families
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0026

open Finset

variable {X : Type*}

def extraBlock (σ : Bool → Bool) : Bool := xor (σ false) (σ true)

def Fits (σ : Bool → Bool) (c : Bool → Bool → Finset X) : Prop :=
  (∀ i, (c i (σ i)).Nonempty) ∧ c (!extraBlock σ) (!σ (!extraBlock σ)) = ∅

theorem fits_unique {σ τ : Bool → Bool} {c : Bool → Bool → Finset X}
    (hσ : Fits σ c) (hτ : Fits τ c) : σ = τ := by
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

theorem fits_of {σ : Bool → Bool} {c : Bool → Bool → Finset X}
    (h₀ : (c false (σ false)).Nonempty) (h₁ : (c true (σ true)).Nonempty)
    (hz : c (!extraBlock σ) (!σ (!extraBlock σ)) = ∅) : Fits σ c :=
  ⟨fun i => by cases i <;> assumption, hz⟩

theorem fits_or_all {c : Bool → Bool → Finset X} (hc : PartsFull c) :
    (∃ σ, Fits σ c) ∨ ∀ i j, (c i j).Nonempty := by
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
  | (left; refine ⟨fun i => cond i false false, fits_of ?_ ?_ ?_⟩ <;> simp [extraBlock] <;>
      assumption)
  | (left; refine ⟨fun i => cond i false true, fits_of ?_ ?_ ?_⟩ <;> simp [extraBlock] <;>
      assumption)
  | (left; refine ⟨fun i => cond i true false, fits_of ?_ ?_ ?_⟩ <;> simp [extraBlock] <;>
      assumption)
  | (left; refine ⟨fun i => cond i true true, fits_of ?_ ?_ ?_⟩ <;> simp [extraBlock] <;>
      assumption)

theorem not_fits {σ : Bool → Bool} {c : Bool → Bool → Finset X}
    (h : ∀ i j, (c i j).Nonempty) : ¬ Fits σ c := fun hσ =>
  (h _ _).ne_empty hσ.2

def pick (σ : Bool → Bool) (c : Bool → Bool → Finset X) : Bool → Finset X := fun i => c i (σ i)

def column (j : Bool) (c : Bool → Bool → Finset X) : Bool → Finset X := fun i => c i j

theorem famFull_pick {σ : Bool → Bool} {c : Bool → Bool → Finset X} (h : Fits σ c) :
    FamFull (pick σ c) := h.1

theorem famFull_column {c : Bool → Bool → Finset X} (h : ∀ i j, (c i j).Nonempty) (j : Bool) :
    FamFull (column j c) := fun i => h i j

theorem forbidden {σ : Bool → Bool} {i j : Bool} (hj : j ≠ σ i) (hi : i ≠ extraBlock σ) :
    i = !extraBlock σ ∧ j = !σ (!extraBlock σ) := by
  have e : i = !extraBlock σ := by
    revert hi
    cases i <;> cases extraBlock σ <;> simp
  refine ⟨e, ?_⟩
  rw [← e]
  revert hj
  cases j <;> cases σ i <;> simp

variable [Fintype X] {d : ℕ}

namespace Cover

variable (C : FamCover Bool X d)

def botFit (σ : Bool → Bool) (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  fun i j => if j = σ i then C.bot (pick σ c) i else ∅

def topFit (σ : Bool → Bool) (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  fun i j => if j = σ i then C.top (pick σ c) i else if i = extraBlock σ then univ else ∅

def botAll (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  fun i j => C.bot (column j c) i

def topAll (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  fun i j => C.top (column j c) i

open Classical in
noncomputable def botTwo (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  if h : ∃ σ, Fits σ c then C.botFit h.choose c else C.botAll c

open Classical in
noncomputable def topTwo (c : Bool → Bool → Finset X) : Bool → Bool → Finset X :=
  if h : ∃ σ, Fits σ c then C.topFit h.choose c else C.topAll c

variable {C}

omit [Fintype X] in
theorem botTwo_fit {σ : Bool → Bool} {c : Bool → Bool → Finset X} (hσ : Fits σ c) :
    C.botTwo c = C.botFit σ c := by
  have h : ∃ σ, Fits σ c := ⟨σ, hσ⟩
  rw [botTwo, dite_eq_left h, fits_unique h.choose_spec hσ]

theorem topTwo_fit {σ : Bool → Bool} {c : Bool → Bool → Finset X} (hσ : Fits σ c) :
    C.topTwo c = C.topFit σ c := by
  have h : ∃ σ, Fits σ c := ⟨σ, hσ⟩
  rw [topTwo, dite_eq_left h, fits_unique h.choose_spec hσ]

omit [Fintype X] in
theorem botTwo_all {c : Bool → Bool → Finset X} (h : ∀ i j, (c i j).Nonempty) :
    C.botTwo c = C.botAll c := by
  rw [botTwo, dite_eq_right]
  rintro ⟨σ, hσ⟩
  exact not_fits h hσ

theorem topTwo_all {c : Bool → Bool → Finset X} (h : ∀ i j, (c i j).Nonempty) :
    C.topTwo c = C.topAll c := by
  rw [topTwo, dite_eq_right]
  rintro ⟨σ, hσ⟩
  exact not_fits h hσ

theorem partsSize_topFit (σ : Bool → Bool) (c : Bool → Bool → Finset X) :
    partsSize (C.topFit σ c) = total (C.top (pick σ c)) + Fintype.card X := by
  simp only [partsSize, total, topFit, Fintype.sum_bool, extraBlock]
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
    Cover (α := Bool → Bool → Finset X) PartsFull partsSize (d + Fintype.card X) where
  bot := C.botTwo
  top := C.topTwo
  full_bot c hc := by
    rcases fits_or_all hc with ⟨σ, hσ⟩ | hall
    · rw [botTwo_fit hσ]
      intro i
      refine ⟨σ i, ?_⟩
      simp only [botFit]
      exact C.full_bot _ (famFull_pick hσ) i
    · rw [botTwo_all hall]
      intro i
      exact ⟨false, C.full_bot _ (famFull_column hall false) i⟩
  bot_le c hc := by
    rcases fits_or_all hc with ⟨σ, hσ⟩ | hall
    · rw [botTwo_fit hσ]
      intro i j
      simp only [botFit]
      split_ifs with hj
      · subst hj
        exact C.bot_le _ (famFull_pick hσ) i
      · exact empty_subset _
    · rw [botTwo_all hall]
      intro i j
      exact C.bot_le _ (famFull_column hall j) i
  le_top c hc := by
    rcases fits_or_all hc with ⟨σ, hσ⟩ | hall
    · rw [topTwo_fit hσ]
      intro i j
      simp only [topFit]
      split_ifs with hj hi
      · subst hj
        exact C.le_top _ (famFull_pick hσ) i
      · exact subset_univ _
      · obtain ⟨rfl, rfl⟩ := forbidden hj hi
        rw [hσ.2]
    · rw [topTwo_all hall]
      intro i j
      exact C.le_top _ (famFull_column hall j) i
  uniform c t hc h₁ h₂ := by
    rcases fits_or_all hc with ⟨σ, hσ⟩ | hall
    · rw [botTwo_fit hσ] at h₁ ⊢
      rw [topTwo_fit hσ] at h₂ ⊢
      have k₁ : C.bot (pick σ c) ≤ pick σ t := fun i => by
        have := h₁ i (σ i)
        simp only [botFit] at this
        exact this
      have k₂ : pick σ t ≤ C.top (pick σ c) := fun i => by
        have := h₂ i (σ i)
        simp only [topFit] at this
        exact this
      have ht : Fits σ t := by
        refine ⟨fun i => (C.full_bot _ (famFull_pick hσ) i).mono (k₁ i), ?_⟩
        have := h₂ (!extraBlock σ) (!σ (!extraBlock σ))
        simp only [topFit] at this
        rw [ite_eq_right (by cases σ (!extraBlock σ) <;> simp),
          ite_eq_right (by cases extraBlock σ <;> simp)] at this
        exact subset_empty.1 this
      obtain ⟨e₁, e₂⟩ := C.uniform _ _ (famFull_pick hσ) k₁ k₂
      rw [botTwo_fit ht, topTwo_fit ht]
      exact ⟨by unfold botFit; rw [e₁], by unfold topFit; rw [e₂]⟩
    · rw [botTwo_all hall] at h₁ ⊢
      rw [topTwo_all hall] at h₂ ⊢
      have ht : ∀ i j, (t i j).Nonempty := fun i j =>
        (C.full_bot _ (famFull_column hall j) i).mono (h₁ i j)
      rw [botTwo_all ht, topTwo_all ht]
      have e (j : Bool) := C.uniform _ (column j t) (famFull_column hall j)
        (fun i => h₁ i j) (fun i => h₂ i j)
      constructor
      · funext i j
        exact congrFun (e j).1 i
      · funext i j
        exact congrFun (e j).2 i
  depth c hc := by
    rcases fits_or_all hc with ⟨σ, hσ⟩ | hall
    · rw [topTwo_fit hσ, partsSize_topFit]
      exact Nat.add_le_add_right (C.depth _ (famFull_pick hσ)) _
    · rw [topTwo_all hall, partsSize_topAll]
      have := C.depth _ (famFull_column hall false)
      have := C.depth _ (famFull_column hall true)
      omega

end Cover

end B0026
