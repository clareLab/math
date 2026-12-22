module

public import B0026.IntervalPartition
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace B0026

open Finset

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {full : Finset Z → Prop} {d : ℕ}

def IsPartition (full : Finset Z → Prop) (d : ℕ) (P : Finset (Finset Z × Finset Z)) : Prop :=
  (∀ I ∈ P, full I.1 ∧ I.1 ⊆ I.2 ∧ d ≤ I.2.card) ∧
    ∀ S, full S → ∃! I, I ∈ P ∧ I.1 ⊆ S ∧ S ⊆ I.2

theorem IntervalPartition.isPartition (C : IntervalPartition full card d) :
    ∃ P, IsPartition full d P := by
  classical
  refine ⟨(univ.filter full).image fun S => (C.bot S, C.top S), ?_, ?_⟩
  · intro I hI
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hI
    have hS := (mem_filter.1 hS).2
    exact ⟨C.full_bot S hS, (C.bot_le S hS).trans (C.le_top S hS), C.le_size_top S hS⟩
  · intro S hS
    refine ⟨(C.bot S, C.top S),
      ⟨mem_image.2 ⟨S, mem_filter.2 ⟨mem_univ _, hS⟩, rfl⟩, C.bot_le S hS, C.le_top S hS⟩, ?_⟩
    rintro I ⟨hI, h₁, h₂⟩
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hI
    obtain ⟨e₁, e₂⟩ := C.uniform T S (mem_filter.1 hT).2 h₁ h₂
    rw [e₁, e₂]

noncomputable def IntervalPartition.ofPartition {P : Finset (Finset Z × Finset Z)}
    (up : ∀ S T, full S → S ⊆ T → full T) (h : IsPartition full d P) :
    IntervalPartition full card d := by
  have key (S : Finset Z) :
      ∃ I : Finset Z × Finset Z, full S → I ∈ P ∧ I.1 ⊆ S ∧ S ⊆ I.2 := by
    by_cases hS : full S
    · obtain ⟨I, hI, -⟩ := h.2 S hS
      exact ⟨I, fun _ => hI⟩
    · exact ⟨(S, S), fun h' => (hS h').elim⟩
  choose pick hpick using key
  exact
    { bot := fun S => (pick S).1
      top := fun S => (pick S).2
      full_bot := fun S hS => (h.1 _ (hpick S hS).1).1
      bot_le := fun S hS => (hpick S hS).2.1
      le_top := fun S hS => (hpick S hS).2.2
      uniform := fun S T hS h₁ h₂ => by
        have hT : full T := up _ _ (h.1 _ (hpick S hS).1).1 h₁
        have e := (h.2 T hT).unique (hpick T hT) ⟨(hpick S hS).1, h₁, h₂⟩
        exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
      le_size_top := fun S hS => (h.1 _ (hpick S hS).1).2.2 }

end B0026
