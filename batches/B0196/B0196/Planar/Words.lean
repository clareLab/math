module

public import B0196.Statements.Main

@[expose] public section

namespace B0196

open B0190.Statements Statements

namespace Planar

def word (n : ℕ) : List Letter := .x :: (List.replicate n .y ++ [.z])

theorem word_zero : word 0 = [.x, .z] := rfl

theorem length_word (n : ℕ) : (word n).length = n + 2 := by
  simp [word]

def wordLetter (n i : ℕ) : Letter := if i = 0 then .x else if i ≤ n then .y else .z

theorem getElem_word (n i : ℕ) (h : i < (word n).length) : (word n)[i] = wordLetter n i := by
  rw [length_word] at h
  rcases i with _ | i
  · rfl
  · simp only [word, List.getElem_cons_succ, wordLetter, Nat.add_one_ne_zero, ite_false]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp [List.getElem_replicate, show i + 1 ≤ n by omega]
    · rw [List.getElem_append_right (by simpa using hi)]
      simp [show ¬ i + 1 ≤ n by omega]

theorem get_word (n : ℕ) (i : Fin (word n).length) : (word n).get i = wordLetter n i :=
  getElem_word n i i.isLt

theorem eq_nil_of_append_cons {p s t : List Letter} {c : Letter} (h : p ++ c :: s = c :: t)
    (hc : c ∉ t) : p = [] ∧ s = t := by
  cases p with
  | nil => simpa using h
  | cons d p =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact absurd (h.2 ▸ List.mem_append_right p List.mem_cons_self) hc

theorem eq_of_append_cons_singleton {p s t : List Letter} {c : Letter}
    (h : p ++ c :: s = t ++ [c]) (hc : c ∉ t) : p = t ∧ s = [] := by
  induction t generalizing p with
  | nil =>
    cases p with
    | nil => simpa using h
    | cons d p => simp at h
  | cons d t ih =>
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hc
    | cons e p =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h (fun hm => hc (List.mem_cons_of_mem _ hm))
      exact ⟨rfl, rfl⟩

theorem x_not_mem (n : ℕ) : Letter.x ∉ List.replicate n .y ++ [.z] := by
  simp [List.mem_replicate]

theorem z_not_mem (n : ℕ) : Letter.z ∉ Letter.x :: List.replicate n .y := by
  simp [List.mem_replicate]

theorem word_eq_append (n : ℕ) : word n = (.x :: List.replicate n .y) ++ [.z] := rfl

theorem step_cases {n : ℕ} {p s : List Letter} {r : wreathLetterPresentation.Name × Bool}
    (h : p ++ wreathLetterPresentation.input r ++ s = word n) :
    (r = (.left, true) ∧ p = [] ∧ s = List.replicate n .y ++ [.z]) ∨
    (∃ m, n = m + 1 ∧ r = (.left, false) ∧ p = [] ∧ s = List.replicate m .y ++ [.z]) ∨
    (r = (.right, true) ∧ p = .x :: List.replicate n .y ∧ s = []) ∨
    (∃ m, n = m + 1 ∧ r = (.right, false) ∧ p = .x :: List.replicate m .y ∧ s = []) := by
  obtain ⟨r, d⟩ := r
  cases r with
  | inner e => exact e.elim
  | left =>
    cases d with
    | true =>
      have h' : p ++ .x :: s = .x :: (List.replicate n .y ++ [.z]) := by
        simpa [Presentation.input, wreathLetterPresentation, wreathPresentation, word] using h
      obtain ⟨rfl, rfl⟩ := eq_nil_of_append_cons h' (x_not_mem n)
      exact .inl ⟨rfl, rfl, rfl⟩
    | false =>
      have h' : p ++ .x :: (.y :: s) = .x :: (List.replicate n .y ++ [.z]) := by
        simpa [Presentation.input, wreathLetterPresentation, wreathPresentation, word] using h
      obtain ⟨rfl, hs⟩ := eq_nil_of_append_cons h' (x_not_mem n)
      cases n with
      | zero => simp at hs
      | succ m =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hs
        exact .inr (.inl ⟨m, rfl, rfl, rfl, hs⟩)
  | right =>
    cases d with
    | true =>
      have h' : p ++ .z :: s = (.x :: List.replicate n .y) ++ [.z] := by
        simpa [Presentation.input, wreathLetterPresentation, wreathPresentation, word] using h
      obtain ⟨rfl, rfl⟩ := eq_of_append_cons_singleton h' (z_not_mem n)
      exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
    | false =>
      have h' : (p ++ [.y]) ++ .z :: s = (.x :: List.replicate n .y) ++ [.z] := by
        simpa [Presentation.input, wreathLetterPresentation, wreathPresentation, word] using h
      obtain ⟨hp, rfl⟩ := eq_of_append_cons_singleton h' (z_not_mem n)
      cases n with
      | zero =>
        have := List.append_inj' (s₂ := []) hp rfl
        simp at this
      | succ m =>
        rw [List.replicate_succ', ← List.cons_append] at hp
        obtain ⟨rfl, -⟩ := List.append_inj' hp rfl
        exact .inr (.inr (.inr ⟨m, rfl, rfl, rfl, rfl⟩))

end Planar

end B0196
