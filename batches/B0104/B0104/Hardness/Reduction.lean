module

public import B0104.Hardness.Cover

@[expose] public section

namespace B0104

open Finset B0001.Statements.Logic B0001.Statements.PNP Statements
open scoped Classical

def decodeCNF : Word → ℕ → Clause → Option CNF
  | [], 0, [] => some []
  | true :: true :: w, k, c => decodeCNF w (k + 1) c
  | true :: false :: w, k, c => decodeCNF w 0 (c ++ [(k, true)])
  | false :: true :: w, k, c => decodeCNF w 0 (c ++ [(k, false)])
  | false :: false :: w, 0, c => (decodeCNF w 0 []).map (c :: ·)
  | _, _, _ => none

theorem decodeCNF_pairs (v : ℕ) (w : Word) (k : ℕ) (c : Clause) :
    decodeCNF ((List.replicate v [true, true]).flatten ++ w) k c = decodeCNF w (k + v) c := by
  induction v generalizing k with
  | zero => simp
  | succ v ih =>
    rw [List.replicate_succ, List.flatten_cons]
    show decodeCNF (true :: true :: ((List.replicate v [true, true]).flatten ++ w)) k c = _
    simp only [decodeCNF]
    rw [ih]
    congr 1
    omega

theorem decodeCNF_lit (l : Lit) (w : Word) (c : Clause) :
    decodeCNF (encLit l ++ w) 0 c = decodeCNF w 0 (c ++ [l]) := by
  obtain ⟨v, b⟩ := l
  simp only [encLit, List.append_assoc]
  rw [decodeCNF_pairs, Nat.zero_add]
  cases b <;> simp [decodeCNF]

theorem decodeCNF_lits (ls : Clause) (w : Word) (c : Clause) :
    decodeCNF (ls.flatMap encLit ++ w) 0 c = decodeCNF w 0 (c ++ ls) := by
  induction ls generalizing c with
  | nil => simp
  | cons l ls ih =>
    rw [List.flatMap_cons, List.append_assoc, decodeCNF_lit, ih]
    simp

theorem decodeCNF_clause (cl : Clause) (w : Word) :
    decodeCNF (encClause cl ++ w) 0 [] = (decodeCNF w 0 []).map (cl :: ·) := by
  simp only [encClause, List.append_assoc]
  rw [decodeCNF_lits]
  simp [decodeCNF]

theorem decodeCNF_encCNF (φ : CNF) : decodeCNF (encCNF φ) 0 [] = some φ := by
  induction φ with
  | nil => simp [encCNF, decodeCNF]
  | cons cl φ ih =>
    have h : encCNF (cl :: φ) = encClause cl ++ encCNF φ := by simp [encCNF]
    simp only [h, decodeCNF_clause, ih, Option.map_some]

theorem encCNF_injective : Function.Injective encCNF := fun φ ψ h =>
  Option.some.inj (by rw [← decodeCNF_encCNF φ, ← decodeCNF_encCNF ψ, h])

theorem length_le_length_flatMap {α β : Type*} (f : α → List β) :
    ∀ {L : List α} {a : α}, a ∈ L → (f a).length ≤ (L.flatMap f).length
  | [], _, h => by simp at h
  | b :: L, a, h => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := length_le_length_flatMap f h
      omega

theorem length_flatten_replicate (v : ℕ) :
    ((List.replicate v [true, true]).flatten).length = 2 * v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

theorem var_lt_length (φ : CNF) : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < (encCNF φ).length := by
  intro cl hcl l hl
  have h1 : (encLit l).length = 2 * l.1 + 2 := by
    obtain ⟨v, b⟩ := l
    cases b <;> simp [encLit] <;> ring
  have h2 := length_le_length_flatMap encLit hl
  have h3 : (cl.flatMap encLit).length ≤ (encClause cl).length := by simp [encClause]
  have h4 := length_le_length_flatMap encClause hcl
  have h5 : (encCNF φ).length = (φ.flatMap encClause).length := rfl
  calc l.1 < 2 * l.1 + 2 :=
        Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left l.1 two_pos) (Nat.lt_add_of_pos_right two_pos)
    _ = (encLit l).length := h1.symm
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ ≤ _ := h4
    _ = _ := h5.symm

noncomputable def reduction (x : Word) : Word :=
  if h : ∃ φ, encCNF φ = x then
    encInstance (x.length + h.choose.length) (2 * x.length) x.length 0
      (coverPattern h.choose x.length)
  else encInstance 1 0 0 0 fun _ _ => false

theorem satLang_iff_reduction (S : Set ℕ) (hS : 0 ∈ S) (x : Word) :
    SATLang x ↔ SupportRestrictedLang S (reduction x) := by
  by_cases h : ∃ φ, encCNF φ = x
  · have hφ : encCNF h.choose = x := h.choose_spec
    rw [reduction, dite_eq_left_of_eq_true (eq_true h), supportRestrictedLang_encInstance,
      zero_error_iff_cover]
    have hN : ∀ cl ∈ h.choose, ∀ l ∈ cl, l.1 < x.length := by
      intro cl hcl l hl
      have h' := var_lt_length h.choose cl hcl l hl
      rwa [hφ] at h'
    rw [← sat_iff_cover _ _ hN]
    constructor
    · rintro ⟨ψ, hψ, hsat⟩
      have : ψ = h.choose := encCNF_injective (hψ.trans hφ.symm)
      exact ⟨hS, this ▸ hsat⟩
    · rintro ⟨_, hsat⟩
      show ∃ φ, encCNF φ = x ∧ Sat φ
      exact ⟨_, hφ, hsat⟩
  · rw [reduction, dite_eq_right_of_eq_false (eq_false h), supportRestrictedLang_encInstance]
    constructor
    · rintro ⟨φ, hφ, _⟩
      exact absurd ⟨φ, hφ⟩ h
    · rintro ⟨_, W, M, hW, _⟩
      have := (hW 0).1
      simp at this
      linarith

end B0104
