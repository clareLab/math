module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Algebra.Group.End

@[expose] public section

namespace B0026

structure IntervalPartition {α : Type*} [PartialOrder α] (full : α → Prop) (size : α → ℕ)
    (d : ℕ) where
  bot : α → α
  top : α → α
  full_bot : ∀ s, full s → full (bot s)
  bot_le : ∀ s, full s → bot s ≤ s
  le_top : ∀ s, full s → s ≤ top s
  uniform : ∀ s t, full s → bot s ≤ t → t ≤ top s → bot t = bot s ∧ top t = top s
  le_size_top : ∀ s, full s → d ≤ size (top s)

namespace IntervalPartition

variable {α β : Type*} [PartialOrder α] [PartialOrder β]
  {fa : α → Prop} {sa : α → ℕ} {fb : β → Prop} {sb : β → ℕ} {d e : ℕ}

def trivial (fa : α → Prop) (sa : α → ℕ) : IntervalPartition fa sa 0 where
  bot := id
  top := id
  full_bot _ h := h
  bot_le _ _ := le_rfl
  le_top _ _ := le_rfl
  uniform _ _ _ h₁ h₂ := ⟨le_antisymm h₂ h₁, le_antisymm h₂ h₁⟩
  le_size_top _ _ := Nat.zero_le _

def mono (C : IntervalPartition fa sa d) (h : e ≤ d) : IntervalPartition fa sa e :=
  { C with le_size_top := fun s hs => h.trans (C.le_size_top s hs) }

def map (C : IntervalPartition fa sa d) (f : α ≃ β) (le_iff : ∀ a b, f a ≤ f b ↔ a ≤ b)
    (full_iff : ∀ a, fb (f a) ↔ fa a) (size_eq : ∀ a, sb (f a) = sa a) :
    IntervalPartition fb sb d where
  bot b := f (C.bot (f.symm b))
  top b := f (C.top (f.symm b))
  full_bot b h := (full_iff _).2 (C.full_bot _ ((full_iff _).1 (by rwa [f.apply_symm_apply])))
  bot_le b h := by
    have hb : fa (f.symm b) := (full_iff _).1 (by rwa [f.apply_symm_apply])
    have := (le_iff _ _).2 (C.bot_le _ hb)
    rwa [f.apply_symm_apply] at this
  le_top b h := by
    have hb : fa (f.symm b) := (full_iff _).1 (by rwa [f.apply_symm_apply])
    have := (le_iff _ _).2 (C.le_top _ hb)
    rwa [f.apply_symm_apply] at this
  uniform b t h h₁ h₂ := by
    have hb : fa (f.symm b) := (full_iff _).1 (by rwa [f.apply_symm_apply])
    have k₁ : C.bot (f.symm b) ≤ f.symm t := (le_iff _ _).1 (by rwa [f.apply_symm_apply])
    have k₂ : f.symm t ≤ C.top (f.symm b) := (le_iff _ _).1 (by rwa [f.apply_symm_apply])
    obtain ⟨e₁, e₂⟩ := C.uniform _ _ hb k₁ k₂
    exact ⟨by rw [e₁], by rw [e₂]⟩
  le_size_top b h := by
    have hb : fa (f.symm b) := (full_iff _).1 (by rwa [f.apply_symm_apply])
    rw [size_eq]
    exact C.le_size_top _ hb

def comap (C : IntervalPartition fb sb d) (f : α ≃ β) (le_iff : ∀ a b, f a ≤ f b ↔ a ≤ b)
    (full_iff : ∀ a, fb (f a) ↔ fa a) (size_eq : ∀ a, sb (f a) = sa a) :
    IntervalPartition fa sa d :=
  C.map f.symm
    (fun a b => by rw [← le_iff, f.apply_symm_apply, f.apply_symm_apply])
    (fun b => by rw [← full_iff, f.apply_symm_apply])
    (fun b => by rw [← size_eq, f.apply_symm_apply])

def prod (A : IntervalPartition fa sa d) (B : IntervalPartition fb sb e) :
    IntervalPartition (fun p : α × β => fa p.1 ∧ fb p.2) (fun p => sa p.1 + sb p.2) (d + e) where
  bot p := (A.bot p.1, B.bot p.2)
  top p := (A.top p.1, B.top p.2)
  full_bot p h := ⟨A.full_bot _ h.1, B.full_bot _ h.2⟩
  bot_le p h := Prod.le_def.2 ⟨A.bot_le _ h.1, B.bot_le _ h.2⟩
  le_top p h := Prod.le_def.2 ⟨A.le_top _ h.1, B.le_top _ h.2⟩
  uniform p t h h₁ h₂ := by
    obtain ⟨a₁, b₁⟩ := Prod.le_def.1 h₁
    obtain ⟨a₂, b₂⟩ := Prod.le_def.1 h₂
    obtain ⟨e₁, e₂⟩ := A.uniform _ _ h.1 a₁ a₂
    obtain ⟨e₃, e₄⟩ := B.uniform _ _ h.2 b₁ b₂
    exact ⟨Prod.ext e₁ e₃, Prod.ext e₂ e₄⟩
  le_size_top p h := Nat.add_le_add (A.le_size_top _ h.1) (B.le_size_top _ h.2)

end IntervalPartition

end B0026
