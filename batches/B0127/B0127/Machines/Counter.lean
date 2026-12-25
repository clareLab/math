module

public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Order.Basic

@[expose] public section

namespace B0127.Machines

inductive Instr where
  | inc (c j : ℕ)
  | dec (c j l : ℕ)

abbrev Program := List Instr

abbrev Config := ℕ × (ℕ → ℕ)

def Instr.apply : Instr → (ℕ → ℕ) → Config
  | .inc c j, m => (j, Function.update m c (m c + 1))
  | .dec c j l, m => if m c = 0 then (l, m) else (j, Function.update m c (m c - 1))

def step (P : Program) : Config → Option Config
  | (0, _) => none
  | (q + 1, m) => (P[q]?).map fun i => i.apply m

def Step (P : Program) (c d : Config) : Prop := step P c = some d

def Halts (P : Program) (c : Config) : Prop :=
  ∃ d, Relation.ReflTransGen (Step P) c d ∧ step P d = none

def Instr.WellFormed (K N : ℕ) : Instr → Prop
  | .inc c j => c < K ∧ j ≤ N
  | .dec c j l => c < K ∧ j ≤ N ∧ l ≤ N

def WellFormed (P : Program) (K : ℕ) : Prop := ∀ i ∈ P, i.WellFormed K P.length

theorem step_zero (P : Program) (m : ℕ → ℕ) : step P (0, m) = none := rfl

theorem step_succ (P : Program) (q : ℕ) (m : ℕ → ℕ) :
    step P (q + 1, m) = (P[q]?).map fun i => i.apply m := rfl

theorem halts_of_step_eq_none {P : Program} {c : Config} (h : step P c = none) : Halts P c :=
  ⟨c, Relation.ReflTransGen.refl, h⟩

theorem halts_of_step {P : Program} {c d : Config} (h : Step P c d) (hd : Halts P d) :
    Halts P c := by
  obtain ⟨e, he, hs⟩ := hd
  exact ⟨e, Relation.ReflTransGen.head h he, hs⟩

theorem halts_of_halts_step {P : Program} {c d : Config} (h : Step P c d) (hc : Halts P c) :
    Halts P d := by
  obtain ⟨e, he, hs⟩ := hc
  rcases Relation.ReflTransGen.cases_head he with rfl | ⟨d', hd', he'⟩
  · rw [Step] at h
    rw [h] at hs
    exact absurd hs (Option.some_ne_none _)
  · rw [Step] at h hd'
    rw [h] at hd'
    cases Option.some.inj hd'
    exact ⟨e, he', hs⟩

theorem halts_step_iff {P : Program} {c d : Config} (h : Step P c d) : Halts P c ↔ Halts P d :=
  ⟨halts_of_halts_step h, halts_of_step h⟩

theorem Instr.apply_fst_le {K N : ℕ} {i : Instr} (hi : i.WellFormed K N) (m : ℕ → ℕ) :
    (i.apply m).1 ≤ N := by
  cases i with
  | inc c j => exact hi.2
  | dec c j l =>
    simp only [Instr.apply]
    split
    · exact hi.2.2
    · exact hi.2.1

theorem Instr.apply_snd_of_le {K N : ℕ} {i : Instr} (hi : i.WellFormed K N) (m : ℕ → ℕ)
    {c : ℕ} (hc : K ≤ c) : (i.apply m).2 c = m c := by
  cases i with
  | inc d j =>
    simp only [Instr.apply]
    exact Function.update_of_ne (by have := hi.1; omega) _ _
  | dec d j l =>
    simp only [Instr.apply]
    split
    · rfl
    · exact Function.update_of_ne (by have := hi.1; omega) _ _

theorem getElem?_of_lt {P : Program} {q : ℕ} (hq : q < P.length) :
    ∃ i, P[q]? = some i ∧ i ∈ P :=
  ⟨P[q], List.getElem?_eq_getElem hq, List.getElem_mem hq⟩

theorem step_isSome {P : Program} {q : ℕ} (m : ℕ → ℕ) (hq : q < P.length) :
    ∃ d, Step P (q + 1, m) d := by
  obtain ⟨i, hi, -⟩ := getElem?_of_lt hq
  exact ⟨i.apply m, by rw [Step, step_succ, hi]; rfl⟩

theorem step_fst_le {P : Program} {K : ℕ} (hP : WellFormed P K) {c d : Config}
    (h : Step P c d) : d.1 ≤ P.length := by
  obtain ⟨q, m⟩ := c
  cases q with
  | zero => rw [Step, step_zero] at h; simp at h
  | succ q =>
    rw [Step, step_succ] at h
    cases hq : P[q]? with
    | none => rw [hq] at h; simp at h
    | some i =>
      rw [hq] at h
      cases Option.some.inj h
      exact Instr.apply_fst_le (hP i (List.mem_of_getElem? hq)) m

theorem step_snd_of_le {P : Program} {K : ℕ} (hP : WellFormed P K) {c d : Config}
    (h : Step P c d) {k : ℕ} (hk : K ≤ k) : d.2 k = c.2 k := by
  obtain ⟨q, m⟩ := c
  cases q with
  | zero => rw [Step, step_zero] at h; simp at h
  | succ q =>
    rw [Step, step_succ] at h
    cases hq : P[q]? with
    | none => rw [hq] at h; simp at h
    | some i =>
      rw [hq] at h
      cases Option.some.inj h
      exact Instr.apply_snd_of_le (hP i (List.mem_of_getElem? hq)) m hk

theorem eq_zero_of_step_eq_none {P : Program} {c : Config} (hc : c.1 ≤ P.length)
    (h : step P c = none) : c.1 = 0 := by
  obtain ⟨q, m⟩ := c
  cases q with
  | zero => rfl
  | succ q =>
    obtain ⟨d, hd⟩ := step_isSome m (show q < P.length from hc)
    rw [Step] at hd
    rw [hd] at h
    exact absurd h (Option.some_ne_none _)

end B0127.Machines
