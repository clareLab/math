module

public import B0126.Code.Load

@[expose] public section

namespace B0126

open B0073 B0073.Network

namespace Network

variable {N : B0073.Network} {F J : Type*}

def occurrence (C : List (N.Transmission F J)) (ℓ : Fin C.length) : ℕ :=
  N.load (C.take ℓ) (C.get ℓ).edge

variable (C : List (N.Transmission F J))

theorem occurrence_lt_load (ℓ : Fin C.length) :
    occurrence C ℓ < N.load C (C.get ℓ).edge := by
  have hd : C.drop ℓ = C.get ℓ :: C.drop ((ℓ : ℕ) + 1) := by
    rw [List.get_eq_getElem]
    exact List.drop_eq_getElem_cons ℓ.2
  have h1 : 1 ≤ N.load (C.drop ℓ) (C.get ℓ).edge := by
    rw [hd, load_cons, ite_eq_left rfl]
    omega
  calc occurrence C ℓ < occurrence C ℓ + 1 := Nat.lt_succ_self _
    _ ≤ N.load (C.take ℓ) (C.get ℓ).edge + N.load (C.drop ℓ) (C.get ℓ).edge := by
        unfold occurrence
        omega
    _ = N.load C (C.get ℓ).edge := by rw [← load_append, List.take_append_drop]

theorem load_take_mono {m m' : ℕ} (h : m ≤ m') (e : N.E) :
    N.load (C.take m) e ≤ N.load (C.take m') e := by
  calc N.load (C.take m) e = N.load ((C.take m').take m) e := by
        rw [List.take_take, Nat.min_eq_left h]
    _ ≤ N.load ((C.take m').take m) e + N.load ((C.take m').drop m) e := Nat.le_add_right _ _
    _ = N.load (C.take m') e := by rw [← load_append, List.take_append_drop]

theorem load_take_succ (ℓ : Fin C.length) (e : N.E) :
    N.load (C.take ((ℓ : ℕ) + 1)) e =
      N.load (C.take ℓ) e + if (C.get ℓ).edge = e then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem ℓ.2, Option.toList_some, load_append, load_cons]
  simp [load, List.get_eq_getElem]

theorem occurrence_lt_of_lt {ℓ ℓ' : Fin C.length} (hlt : ℓ < ℓ')
    (he : (C.get ℓ).edge = (C.get ℓ').edge) : occurrence C ℓ < occurrence C ℓ' := by
  unfold occurrence
  rw [← he]
  calc N.load (C.take ℓ) (C.get ℓ).edge < N.load (C.take ℓ) (C.get ℓ).edge + 1 :=
        Nat.lt_succ_self _
    _ = N.load (C.take ((ℓ : ℕ) + 1)) (C.get ℓ).edge := by rw [load_take_succ, ite_eq_left rfl]
    _ ≤ N.load (C.take ℓ') (C.get ℓ).edge := load_take_mono C (Fin.lt_def.mp hlt) _

theorem eq_of_occurrence_eq {ℓ ℓ' : Fin C.length} (he : (C.get ℓ).edge = (C.get ℓ').edge)
    (ho : occurrence C ℓ = occurrence C ℓ') : ℓ = ℓ' := by
  rcases lt_trichotomy ℓ ℓ' with h | h | h
  · exact absurd ho (occurrence_lt_of_lt C h he).ne
  · exact h
  · exact absurd ho.symm (occurrence_lt_of_lt C h he.symm).ne

theorem exists_get_of_mem_take {α : Type*} {l : List α} {ℓ : ℕ} {t : α} (h : t ∈ l.take ℓ) :
    ∃ i : Fin l.length, (i : ℕ) < ℓ ∧ l.get i = t := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have hi0 : i < min ℓ l.length := by
    rw [← List.length_take]
    exact hi
  exact ⟨⟨i, lt_of_lt_of_le hi0 (Nat.min_le_right _ _)⟩, lt_of_lt_of_le hi0 (Nat.min_le_left _ _),
    by simp⟩

end Network

end B0126
