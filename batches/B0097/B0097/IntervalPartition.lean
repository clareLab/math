module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace B0097

open Finset

structure IntervalPartition {α : Type*} (F : Finset α → Prop) (q : ℕ) where
  bot : Finset α → Finset α
  top : Finset α → Finset α
  bot_subset : ∀ S, F S → bot S ⊆ S
  subset_top : ∀ S, F S → S ⊆ top S
  interval : ∀ S T, F S → bot S ⊆ T → T ⊆ top S → F T ∧ bot T = bot S ∧ top T = top S
  le_card_top : ∀ S, F S → q ≤ (top S).card

namespace IntervalPartition

variable {α : Type*} {F G : Finset α → Prop} {p q : ℕ}

theorem bot_subset_top (C : IntervalPartition F q) {S : Finset α} (h : F S) :
    C.bot S ⊆ C.top S :=
  (C.bot_subset S h).trans (C.subset_top S h)

theorem top_mem (C : IntervalPartition F q) {S : Finset α} (h : F S) : F (C.top S) :=
  (C.interval S (C.top S) h (C.bot_subset_top h) subset_rfl).1

theorem bot_mem (C : IntervalPartition F q) {S : Finset α} (h : F S) : F (C.bot S) :=
  (C.interval S (C.bot S) h subset_rfl (C.bot_subset_top h)).1

def mono (C : IntervalPartition F q) (h : p ≤ q) : IntervalPartition F p :=
  { C with le_card_top := fun S hS => h.trans (C.le_card_top S hS) }

def congr (C : IntervalPartition F q) (h : ∀ S, F S ↔ G S) : IntervalPartition G q where
  bot := C.bot
  top := C.top
  bot_subset S hS := C.bot_subset S ((h S).2 hS)
  subset_top S hS := C.subset_top S ((h S).2 hS)
  interval S T hS h₁ h₂ := by
    obtain ⟨a, b, c⟩ := C.interval S T ((h S).2 hS) h₁ h₂
    exact ⟨(h T).1 a, b, c⟩
  le_card_top S hS := C.le_card_top S ((h S).2 hS)

def ofEmpty (h : ∀ S, ¬ F S) (q : ℕ) : IntervalPartition F q where
  bot := id
  top := id
  bot_subset S hS := (h S hS).elim
  subset_top S hS := (h S hS).elim
  interval S _ hS := (h S hS).elim
  le_card_top S hS := (h S hS).elim

open scoped Classical in
noncomputable def union (C : IntervalPartition F q) (D : IntervalPartition G q)
    (h : ∀ S, F S → ¬ G S) : IntervalPartition (fun S => F S ∨ G S) q where
  bot S := if F S then C.bot S else D.bot S
  top S := if F S then C.top S else D.top S
  bot_subset S hS := by
    by_cases hF : F S
    · rw [ite_eq_left hF]
      exact C.bot_subset S hF
    · rw [ite_eq_right hF]
      exact D.bot_subset S (hS.resolve_left hF)
  subset_top S hS := by
    by_cases hF : F S
    · rw [ite_eq_left hF]
      exact C.subset_top S hF
    · rw [ite_eq_right hF]
      exact D.subset_top S (hS.resolve_left hF)
  interval S T hS h₁ h₂ := by
    by_cases hF : F S
    · rw [ite_eq_left hF] at h₁ h₂
      obtain ⟨a, b, c⟩ := C.interval S T hF h₁ h₂
      exact ⟨Or.inl a, by rw [ite_eq_left a, ite_eq_left hF, b],
        by rw [ite_eq_left a, ite_eq_left hF, c]⟩
    · rw [ite_eq_right hF] at h₁ h₂
      obtain ⟨a, b, c⟩ := D.interval S T (hS.resolve_left hF) h₁ h₂
      have hT : ¬ F T := fun f => h T f a
      exact ⟨Or.inr a, by rw [ite_eq_right hT, ite_eq_right hF, b],
        by rw [ite_eq_right hT, ite_eq_right hF, c]⟩
  le_card_top S hS := by
    by_cases hF : F S
    · rw [ite_eq_left hF]
      exact C.le_card_top S hF
    · rw [ite_eq_right hF]
      exact D.le_card_top S (hS.resolve_left hF)

variable [DecidableEq α]

def prod (C : IntervalPartition F p) (D : IntervalPartition G q) (M N : Finset α)
    (hMN : Disjoint M N) (hF : ∀ S, F S → S ⊆ M) (hG : ∀ S, G S → S ⊆ N) :
    IntervalPartition (fun S => S ⊆ M ∪ N ∧ F (S ∩ M) ∧ G (S ∩ N)) (p + q) where
  bot S := C.bot (S ∩ M) ∪ D.bot (S ∩ N)
  top S := C.top (S ∩ M) ∪ D.top (S ∩ N)
  bot_subset S hS := union_subset ((C.bot_subset _ hS.2.1).trans inter_subset_left)
    ((D.bot_subset _ hS.2.2).trans inter_subset_left)
  subset_top S hS x hx := by
    rcases mem_union.1 (hS.1 hx) with h | h
    · exact mem_union_left _ (C.subset_top _ hS.2.1 (mem_inter.2 ⟨hx, h⟩))
    · exact mem_union_right _ (D.subset_top _ hS.2.2 (mem_inter.2 ⟨hx, h⟩))
  interval S T hS h₁ h₂ := by
    have tm := hF _ (C.top_mem hS.2.1)
    have tn := hG _ (D.top_mem hS.2.2)
    have bm : C.bot (S ∩ M) ⊆ M := (C.bot_subset _ hS.2.1).trans inter_subset_right
    have bn : D.bot (S ∩ N) ⊆ N := (D.bot_subset _ hS.2.2).trans inter_subset_right
    have k₁ : C.bot (S ∩ M) ⊆ T ∩ M := subset_inter (subset_union_left.trans h₁) bm
    have k₂ : D.bot (S ∩ N) ⊆ T ∩ N := subset_inter (subset_union_right.trans h₁) bn
    have k₃ : T ∩ M ⊆ C.top (S ∩ M) := by
      intro x hx
      obtain ⟨hxT, hxM⟩ := mem_inter.1 hx
      rcases mem_union.1 (h₂ hxT) with h | h
      · exact h
      · exact absurd (tn h) (disjoint_left.1 hMN hxM)
    have k₄ : T ∩ N ⊆ D.top (S ∩ N) := by
      intro x hx
      obtain ⟨hxT, hxN⟩ := mem_inter.1 hx
      rcases mem_union.1 (h₂ hxT) with h | h
      · exact absurd (tm h) (disjoint_right.1 hMN hxN)
      · exact h
    obtain ⟨a₁, b₁, c₁⟩ := C.interval _ _ hS.2.1 k₁ k₃
    obtain ⟨a₂, b₂, c₂⟩ := D.interval _ _ hS.2.2 k₂ k₄
    exact ⟨⟨h₂.trans (union_subset_union tm tn), a₁, a₂⟩, by rw [b₁, b₂], by rw [c₁, c₂]⟩
  le_card_top S hS := by
    rw [card_union_of_disjoint (hMN.mono (hF _ (C.top_mem hS.2.1)) (hG _ (D.top_mem hS.2.2)))]
    exact Nat.add_le_add (C.le_card_top _ hS.2.1) (D.le_card_top _ hS.2.2)

def cube (V : Finset α) : IntervalPartition (fun S => S ⊆ V) V.card where
  bot _ := ∅
  top _ := V
  bot_subset S _ := empty_subset S
  subset_top _ hS := hS
  interval _ _ _ _ h₂ := ⟨h₂, rfl, rfl⟩
  le_card_top _ _ := le_rfl

theorem exists_partition (C : IntervalPartition F q) (N : Finset α) (H : Finset α → Prop)
    (hF : ∀ S, F S ↔ S ⊆ N ∧ H S) :
    ∃ P : Finset (Finset α × Finset α),
      (∀ I ∈ P, I.1 ⊆ I.2 ∧ I.2 ⊆ N ∧ q ≤ I.2.card ∧ ∀ S, I.1 ⊆ S → S ⊆ I.2 → H S) ∧
        ∀ S, S ⊆ N → H S → ∃! I, I ∈ P ∧ I.1 ⊆ S ∧ S ⊆ I.2 := by
  classical
  refine ⟨(N.powerset.filter F).image fun S => (C.bot S, C.top S), ?_, ?_⟩
  · intro I hI
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hI
    have hS' : F S := (mem_filter.1 hS).2
    exact ⟨C.bot_subset_top hS', ((hF _).1 (C.top_mem hS')).1, C.le_card_top S hS',
      fun T h₁ h₂ => ((hF T).1 (C.interval S T hS' h₁ h₂).1).2⟩
  · intro S hSN hH
    have hS : F S := (hF S).2 ⟨hSN, hH⟩
    refine ⟨(C.bot S, C.top S), ⟨mem_image.2 ⟨S, mem_filter.2 ⟨mem_powerset.2 hSN, hS⟩, rfl⟩,
      C.bot_subset S hS, C.subset_top S hS⟩, ?_⟩
    rintro I ⟨hI, h₁, h₂⟩
    obtain ⟨S', hS', rfl⟩ := mem_image.1 hI
    obtain ⟨-, b, c⟩ := C.interval S' S (mem_filter.1 hS').2 h₁ h₂
    rw [b, c]

end IntervalPartition

end B0097
