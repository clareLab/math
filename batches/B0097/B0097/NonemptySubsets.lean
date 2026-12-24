module

public import B0097.OddCycle
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace B0097

open Finset

section Restriction

variable {n d : ℕ}

def castSuccImage (S : Finset (Fin n)) : Finset (Fin (n + 1)) := S.map Fin.castSuccEmb

def castSuccPreimage (A : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun x => x.castSucc ∈ A

theorem mem_castSuccImage {S : Finset (Fin n)} {x : Fin n} :
    x.castSucc ∈ castSuccImage S ↔ x ∈ S := by
  simp [castSuccImage]

theorem mem_castSuccPreimage {A : Finset (Fin (n + 1))} {x : Fin n} :
    x ∈ castSuccPreimage A ↔ x.castSucc ∈ A := by
  simp [castSuccPreimage]

theorem exists_of_mem_castSuccImage {S : Finset (Fin n)} {y : Fin (n + 1)}
    (h : y ∈ castSuccImage S) : ∃ x ∈ S, x.castSucc = y := by
  simpa [castSuccImage] using h

theorem card_le_card_castSuccPreimage (A : Finset (Fin (n + 1))) :
    A.card ≤ (castSuccPreimage A).card + 1 := by
  have sub : A ⊆ castSuccImage (castSuccPreimage A) ∪ {Fin.last n} := by
    intro y hy
    rcases Fin.eq_castSucc_or_eq_last y with ⟨x, rfl⟩ | rfl
    · exact mem_union_left _ (mem_castSuccImage.2 (mem_castSuccPreimage.2 hy))
    · exact mem_union_right _ (mem_singleton_self _)
  calc A.card ≤ (castSuccImage (castSuccPreimage A) ∪ {Fin.last n}).card := card_le_card sub
    _ ≤ (castSuccImage (castSuccPreimage A)).card +
        ({Fin.last n} : Finset (Fin (n + 1))).card := card_union_le _ _
    _ = (castSuccPreimage A).card + 1 := by simp [castSuccImage]

def restrictCastSucc (C : IntervalPartition (fun S : Finset (Fin (n + 1)) => S.Nonempty) d) :
    IntervalPartition (fun S : Finset (Fin n) => S.Nonempty) (d - 1) where
  bot S := castSuccPreimage (C.bot (castSuccImage S))
  top S := castSuccPreimage (C.top (castSuccImage S))
  bot_subset S hS x hx :=
    mem_castSuccImage.1 (C.bot_subset _ (hS.map (f := Fin.castSuccEmb))
      (mem_castSuccPreimage.1 hx))
  subset_top S hS x hx :=
    mem_castSuccPreimage.2 (C.subset_top _ (hS.map (f := Fin.castSuccEmb))
      (mem_castSuccImage.2 hx))
  interval S T hS h₁ h₂ := by
    have hS' : (castSuccImage S).Nonempty := hS.map
    have k₁ : C.bot (castSuccImage S) ⊆ castSuccImage T := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := exists_of_mem_castSuccImage (C.bot_subset _ hS' hy)
      exact mem_castSuccImage.2 (h₁ (mem_castSuccPreimage.2 hy))
    have k₂ : castSuccImage T ⊆ C.top (castSuccImage S) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := exists_of_mem_castSuccImage hy
      exact mem_castSuccPreimage.1 (h₂ hx)
    obtain ⟨-, e₁, e₂⟩ := C.interval _ _ hS' k₁ k₂
    obtain ⟨y, hy⟩ := C.bot_mem hS'
    obtain ⟨x, -, rfl⟩ := exists_of_mem_castSuccImage (C.bot_subset _ hS' hy)
    exact ⟨⟨x, h₁ (mem_castSuccPreimage.2 hy)⟩, by rw [e₁], by rw [e₂]⟩
  le_card_top S hS := by
    have h₁ : d ≤ (C.top (castSuccImage S)).card := C.le_card_top _ hS.map
    have h₂ := card_le_card_castSuccPreimage (C.top (castSuccImage S))
    show d - 1 ≤ (castSuccPreimage (C.top (castSuccImage S))).card
    omega

noncomputable def nonemptyFin (n : ℕ) :
    IntervalPartition (fun S : Finset (Fin n) => S.Nonempty) ((n + 1) / 2) :=
  if h : n % 2 = 1 then oddPartition h
  else (restrictCastSucc (oddPartition (n := n + 1) (by omega))).mono (by omega)

end Restriction

section Transport

variable {α : Type*} (V : Finset α)

noncomputable def enumeration : Fin V.card ↪ α :=
  V.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ V))

theorem enumeration_mem (i : Fin V.card) : enumeration V i ∈ V := (V.equivFin.symm i).2

theorem enumeration_equivFin (x : V) : enumeration V (V.equivFin x) = x := by
  simp [enumeration]

theorem map_enumeration_subset (U : Finset (Fin V.card)) : U.map (enumeration V) ⊆ V := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := mem_map.1 hx
  exact enumeration_mem V i

variable [DecidableEq α]

noncomputable def preimageEnumeration (S : Finset α) : Finset (Fin V.card) :=
  univ.filter fun i => enumeration V i ∈ S

theorem map_preimageEnumeration {S : Finset α} (hS : S ⊆ V) :
    (preimageEnumeration V S).map (enumeration V) = S := by
  ext x
  simp only [mem_map, preimageEnumeration, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    exact ⟨V.equivFin ⟨x, hS hx⟩, by rw [enumeration_equivFin]; exact hx,
      enumeration_equivFin V ⟨x, hS hx⟩⟩

theorem preimageEnumeration_map (U : Finset (Fin V.card)) :
    preimageEnumeration V (U.map (enumeration V)) = U := by
  ext i
  simp only [preimageEnumeration, mem_filter, mem_univ, true_and, mem_map']

theorem preimageEnumeration_mono {S T : Finset α} (h : S ⊆ T) :
    preimageEnumeration V S ⊆ preimageEnumeration V T := by
  intro i hi
  simp only [preimageEnumeration, mem_filter, mem_univ, true_and] at hi ⊢
  exact h hi

variable {G : Finset (Fin V.card) → Prop} {q : ℕ}

noncomputable def transport (C : IntervalPartition G q) :
    IntervalPartition (fun S => S ⊆ V ∧ G (preimageEnumeration V S)) q where
  bot S := (C.bot (preimageEnumeration V S)).map (enumeration V)
  top S := (C.top (preimageEnumeration V S)).map (enumeration V)
  bot_subset S hS := by
    have h : (C.bot (preimageEnumeration V S)).map (enumeration V) ⊆
        (preimageEnumeration V S).map (enumeration V) :=
          map_subset_map.2 (C.bot_subset _ hS.2)
    rwa [map_preimageEnumeration V hS.1] at h
  subset_top S hS := by
    have h : (preimageEnumeration V S).map (enumeration V) ⊆
        (C.top (preimageEnumeration V S)).map (enumeration V) :=
          map_subset_map.2 (C.subset_top _ hS.2)
    rwa [map_preimageEnumeration V hS.1] at h
  interval S T hS h₁ h₂ := by
    have hT : T ⊆ V := h₂.trans (map_enumeration_subset V _)
    have k₁ : C.bot (preimageEnumeration V S) ⊆ preimageEnumeration V T := by
      have h := preimageEnumeration_mono V h₁
      rwa [preimageEnumeration_map] at h
    have k₂ : preimageEnumeration V T ⊆ C.top (preimageEnumeration V S) := by
      have h := preimageEnumeration_mono V h₂
      rwa [preimageEnumeration_map] at h
    obtain ⟨a, b, c⟩ := C.interval _ _ hS.2 k₁ k₂
    exact ⟨⟨hT, a⟩, by rw [b], by rw [c]⟩
  le_card_top S hS := by
    rw [card_map]
    exact C.le_card_top _ hS.2

noncomputable def nonemptySubsets :
    IntervalPartition (fun S => S ⊆ V ∧ S.Nonempty) ((V.card + 1) / 2) :=
  (transport V (nonemptyFin V.card)).congr fun S => by
    constructor
    · rintro ⟨hS, h⟩
      refine ⟨hS, ?_⟩
      have e := map_preimageEnumeration V hS
      rw [← e]
      exact map_nonempty.2 h
    · rintro ⟨hS, h⟩
      refine ⟨hS, ?_⟩
      have e := map_preimageEnumeration V hS
      rw [← e] at h
      exact map_nonempty.1 h

end Transport

end B0097
