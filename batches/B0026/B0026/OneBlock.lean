module

public import B0026.OddCycle
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

namespace B0026

open Finset

variable {n d : ℕ}

def up (S : Finset (Fin n)) : Finset (Fin (n + 1)) := S.map Fin.castSuccEmb

def down (A : Finset (Fin (n + 1))) : Finset (Fin n) := univ.filter fun x => x.castSucc ∈ A

theorem mem_up {S : Finset (Fin n)} {x : Fin n} : x.castSucc ∈ up S ↔ x ∈ S := by
  simp [up]

theorem mem_down {A : Finset (Fin (n + 1))} {x : Fin n} : x ∈ down A ↔ x.castSucc ∈ A := by
  simp [down]

theorem exists_of_mem_up {S : Finset (Fin n)} {y : Fin (n + 1)} (h : y ∈ up S) :
    ∃ x ∈ S, x.castSucc = y := by
  simpa [up] using h

theorem card_le_down (A : Finset (Fin (n + 1))) : A.card ≤ (down A).card + 1 := by
  have sub : A ⊆ up (down A) ∪ {Fin.last n} := by
    intro y hy
    rcases Fin.eq_castSucc_or_eq_last y with ⟨x, rfl⟩ | rfl
    · exact mem_union_left _ (mem_up.2 (mem_down.2 hy))
    · exact mem_union_right _ (mem_singleton_self _)
  calc A.card ≤ (up (down A) ∪ {Fin.last n}).card := card_le_card sub
    _ ≤ (up (down A)).card + ({Fin.last n} : Finset (Fin (n + 1))).card := card_union_le _ _
    _ = (down A).card + 1 := by simp [up]

def restrict (C : IntervalPartition (α := Finset (Fin (n + 1))) Finset.Nonempty card d) :
    IntervalPartition (α := Finset (Fin n)) Finset.Nonempty card (d - 1) where
  bot S := down (C.bot (up S))
  top S := down (C.top (up S))
  full_bot S hS := by
    obtain ⟨y, hy⟩ := C.full_bot _ (hS.map (f := Fin.castSuccEmb))
    obtain ⟨x, -, rfl⟩ := exists_of_mem_up (C.bot_le _ (hS.map (f := Fin.castSuccEmb)) hy)
    exact ⟨x, mem_down.2 hy⟩
  bot_le S hS x hx := mem_up.1 (C.bot_le _ (hS.map (f := Fin.castSuccEmb)) (mem_down.1 hx))
  le_top S hS x hx := mem_down.2 (C.le_top _ (hS.map (f := Fin.castSuccEmb)) (mem_up.2 hx))
  uniform S T hS h₁ h₂ := by
    have hS' : (up S).Nonempty := hS.map
    have k₁ : C.bot (up S) ⊆ up T := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := exists_of_mem_up (C.bot_le _ hS' hy)
      exact mem_up.2 (h₁ (mem_down.2 hy))
    have k₂ : up T ⊆ C.top (up S) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := exists_of_mem_up hy
      exact mem_down.1 (h₂ hx)
    obtain ⟨e₁, e₂⟩ := C.uniform _ _ hS' k₁ k₂
    exact ⟨by rw [e₁], by rw [e₂]⟩
  le_size_top S hS := by
    have h₁ : d ≤ (C.top (up S)).card := C.le_size_top (up S) hS.map
    have h₂ := card_le_down (C.top (up S))
    show d - 1 ≤ (down (C.top (up S))).card
    omega

theorem oneBlock (hn : 0 < n) :
    Nonempty (IntervalPartition (α := Finset (Fin n)) Finset.Nonempty card ((n + 1) / 2)) := by
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨k, rfl⟩ := h
    exact ⟨(restrict (oddPartition (n := k + k + 1) (by omega))).mono (by omega)⟩
  · obtain ⟨k, rfl⟩ := h
    exact ⟨oddPartition (by omega)⟩

end B0026
