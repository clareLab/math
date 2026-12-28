module

public import B0174.Integer.Hypothesis
public import B0174.Graded.Main

@[expose] public section

namespace B0174

open Matrix Finset

noncomputable section

def Monomial.deg : Monomial → ℕ
  | .one => 0
  | .x => 1
  | .y => 1
  | .x2 => 2
  | .xy => 2
  | .y2 => 2
  | .x3 => 3
  | .x2y => 3
  | .xy2 => 3
  | .y3 => 3
  | .top => 4

def xStep : Monomial → Option (Monomial × Fin 5)
  | .one => some (.x, 0)
  | .x => some (.x2, 0)
  | .y => some (.xy, 0)
  | .x2 => some (.x3, 0)
  | .xy => some (.x2y, 0)
  | .y2 => some (.xy2, 0)
  | .x3 => some (.top, 4)
  | .x2y => some (.top, 3)
  | .xy2 => some (.top, 2)
  | .y3 => some (.top, 1)
  | .top => none

def yStep : Monomial → Option (Monomial × Fin 5)
  | .one => some (.y, 0)
  | .x => some (.xy, 0)
  | .y => some (.y2, 0)
  | .x2 => some (.x2y, 0)
  | .xy => some (.xy2, 0)
  | .y2 => some (.y3, 0)
  | .x3 => some (.top, 3)
  | .x2y => some (.top, 2)
  | .xy2 => some (.top, 1)
  | .y3 => some (.top, 0)
  | .top => none

theorem xStep_deg {t t' : Monomial} {b : Fin 5} (h : xStep t = some (t', b)) :
    t'.deg = t.deg + 1 := by
  cases t <;> simp only [xStep, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, -⟩ := h <;> rfl

theorem yStep_deg {t t' : Monomial} {b : Fin 5} (h : yStep t = some (t', b)) :
    t'.deg = t.deg + 1 := by
  cases t <;> simp only [yStep, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, -⟩ := h <;> rfl

theorem yStep_ne_four {t t' : Monomial} {b : Fin 5} (h : yStep t = some (t', b)) : b ≠ 4 := by
  cases t <;> simp only [yStep, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨-, rfl⟩ := h <;> decide

theorem Monomial.deg_le (t : Monomial) : t.deg ≤ 4 := by
  cases t <;> decide

section General

variable {V E : Type*}

def gradedMap (step : Monomial → Option (Monomial × Fin 5)) (β : Fin 5 → V → Option V) :
    Monomial × V ⊕ E → Option (Monomial × V ⊕ E)
  | .inl (t, v) => (step t).bind fun c => (β c.2 v).map fun w => .inl (c.1, w)
  | .inr _ => none

def totalDeg : Monomial × V ⊕ E → ℕ
  | .inl (t, _) => t.deg
  | .inr _ => 0

def gradedLabel : Monomial × V ⊕ E → Monomial
  | .inl (t, _) => t
  | .inr _ => .one

theorem totalDeg_eq_deg_gradedLabel (j : Monomial × V ⊕ E) :
    totalDeg j = (gradedLabel j).deg := by
  rcases j with ⟨t, v⟩ | k <;> rfl

theorem gradedMap_inl {step : Monomial → Option (Monomial × Fin 5)} {β : Fin 5 → V → Option V}
    {t : Monomial} {v : V} {i : Monomial × V ⊕ E}
    (h : gradedMap (E := E) step β (.inl (t, v)) = some i) :
    ∃ t' b w, step t = some (t', b) ∧ β b v = some w ∧ i = .inl (t', w) := by
  simp only [gradedMap] at h
  cases hs : step t with
  | none => rw [hs] at h; exact absurd h (by simp)
  | some c =>
    rw [hs, Option.bind_some] at h
    cases hb : β c.2 v with
    | none => rw [hb] at h; exact absurd h (by simp)
    | some w =>
      rw [hb, Option.map_some, Option.some.injEq] at h
      exact ⟨c.1, c.2, w, rfl, hb, h.symm⟩

theorem gradedMap_deg (step : Monomial → Option (Monomial × Fin 5)) (β : Fin 5 → V → Option V)
    (hstep : ∀ t t' b, step t = some (t', b) → t'.deg = t.deg + 1) (j i : Monomial × V ⊕ E)
    (h : gradedMap step β j = some i) : totalDeg i = totalDeg j + 1 := by
  rcases j with ⟨t, v⟩ | k
  · obtain ⟨t', b, w, hs, -, rfl⟩ := gradedMap_inl h
    exact hstep t t' b hs
  · exact absurd h (by simp [gradedMap])

theorem totalDeg_le (j : Monomial × V ⊕ E) : totalDeg j ≤ 4 := by
  rcases j with ⟨t, v⟩ | k
  · exact t.deg_le
  · exact Nat.zero_le _

theorem iteratePartial_inr (f : Monomial × V ⊕ E → Option (Monomial × V ⊕ E))
    (hf : ∀ k, f (.inr k) = none) (_hf' : ∀ j k, f j ≠ some (.inr k)) (k : E) (n : ℕ)
    (i : Monomial × V ⊕ E) (h : iteratePartial f n (.inr k) = some i) : n = 0 ∧ i = .inr k := by
  induction n generalizing i with
  | zero =>
    rw [iteratePartial_zero, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  | succ n ih =>
    rw [iteratePartial_succ] at h
    cases hn : iteratePartial f n (.inr k) with
    | none => rw [hn] at h; exact absurd h (by simp)
    | some l =>
      rw [hn, Option.bind_some] at h
      obtain ⟨-, rfl⟩ := ih l hn
      rw [hf] at h
      exact absurd h (by simp)

theorem iteratePartial_to_inr (f : Monomial × V ⊕ E → Option (Monomial × V ⊕ E))
    (hf' : ∀ j k, f j ≠ some (.inr k)) (n : ℕ) (j : Monomial × V ⊕ E) (k : E)
    (h : iteratePartial f n j = some (.inr k)) : n = 0 ∧ j = .inr k := by
  cases n with
  | zero =>
    rw [iteratePartial_zero, Option.some.injEq] at h
    exact ⟨rfl, h⟩
  | succ n =>
    rw [iteratePartial_succ] at h
    cases hn : iteratePartial f n j with
    | none => rw [hn] at h; exact absurd h (by simp)
    | some l =>
      rw [hn, Option.bind_some] at h
      exact absurd h (hf' l k)

variable (step : Monomial → Option (Monomial × Fin 5)) (β : Fin 5 → V → Option V)
  (hstep : ∀ t t' b, step t = some (t', b) → t'.deg = t.deg + 1)
  (hβ : ∀ b v v' w, β b v = some w → β b v' = some w → v = v')

theorem gradedMap_inr (k : E) : gradedMap step β (.inr k) = none := rfl

theorem gradedMap_ne_inr (j : Monomial × V ⊕ E) (k : E) : gradedMap step β j ≠ some (.inr k) := by
  rcases j with ⟨t, v⟩ | k'
  · intro h
    obtain ⟨t', b, w, -, -, e⟩ := gradedMap_inl h
    exact absurd e (by simp)
  · simp [gradedMap]

include hβ in
theorem iteratePartial_gradedMap_inl_injective (n : ℕ) (t : Monomial) (v v' : V)
    (i : Monomial × V ⊕ E)
    (h : iteratePartial (gradedMap step β) n (.inl (t, v)) = some i)
    (h' : iteratePartial (gradedMap step β) n (.inl (t, v')) = some i) : v = v' := by
  induction n generalizing t v v' with
  | zero =>
    rw [iteratePartial_zero, Option.some.injEq] at h h'
    rw [← h'] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.2
  | succ n ih =>
    rw [show n + 1 = 1 + n from add_comm n 1, iteratePartial_add, iteratePartial_one] at h h'
    cases h1 : gradedMap (E := E) step β (.inl (t, v)) with
    | none => rw [h1] at h; exact absurd h (by simp)
    | some l =>
      cases h1' : gradedMap (E := E) step β (.inl (t, v')) with
      | none => rw [h1'] at h'; exact absurd h' (by simp)
      | some l' =>
        rw [h1, Option.bind_some] at h
        rw [h1', Option.bind_some] at h'
        obtain ⟨t₁, b, w, hs, hb, rfl⟩ := gradedMap_inl h1
        obtain ⟨t₁', b', w', hs', hb', rfl⟩ := gradedMap_inl h1'
        rw [hs, Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        have hw := ih t₁ w w' h h'
        subst hw
        exact hβ b v v' w hb hb'

include hstep hβ in
theorem gradedLabel_injOn_descendants (i j j' : Monomial × V ⊕ E) (n n' : ℕ)
    (h : iteratePartial (gradedMap step β) n j = some i)
    (h' : iteratePartial (gradedMap step β) n' j' = some i)
    (hl : gradedLabel j = gradedLabel j') : j = j' := by
  have hdeg := fun a b c => gradedMap_deg (E := E) step β hstep a b c
  have e1 := iteratePartial_deg _ totalDeg hdeg n j i h
  have e2 := iteratePartial_deg _ totalDeg hdeg n' j' i h'
  have hdj : totalDeg j = totalDeg j' := by
    rw [totalDeg_eq_deg_gradedLabel, totalDeg_eq_deg_gradedLabel, hl]
  have hnn : n = n' := by omega
  subst hnn
  rcases j with ⟨t, v⟩ | k
  · rcases j' with ⟨t', v'⟩ | k'
    · simp only [gradedLabel] at hl
      subst hl
      rw [iteratePartial_gradedMap_inl_injective step β hβ n t v v' i h h']
    · obtain ⟨rfl, rfl⟩ := iteratePartial_inr _ (gradedMap_inr step β)
        (gradedMap_ne_inr step β) k' n i h'
      obtain ⟨-, e⟩ := iteratePartial_to_inr _ (gradedMap_ne_inr step β) 0 _ k' h
      exact absurd e (by simp)
  · obtain ⟨rfl, rfl⟩ := iteratePartial_inr _ (gradedMap_inr step β) (gradedMap_ne_inr step β)
      k n i h
    obtain ⟨-, e⟩ := iteratePartial_to_inr _ (gradedMap_ne_inr step β) 0 _ k h'
    exact e.symm

include hstep in
theorem gradedLabel_injOn_ancestors (j i i' : Monomial × V ⊕ E) (n n' : ℕ)
    (h : iteratePartial (gradedMap step β) n j = some i)
    (h' : iteratePartial (gradedMap step β) n' j = some i')
    (hl : gradedLabel i = gradedLabel i') : i = i' := by
  have hdeg := fun a b c => gradedMap_deg (E := E) step β hstep a b c
  have e1 := iteratePartial_deg _ totalDeg hdeg n j i h
  have e2 := iteratePartial_deg _ totalDeg hdeg n' j i' h'
  have hdi : totalDeg i = totalDeg i' := by
    rw [totalDeg_eq_deg_gradedLabel, totalDeg_eq_deg_gradedLabel, hl]
  have hnn : n = n' := by omega
  subst hnn
  rw [h] at h'
  exact Option.some.inj h'

end General

end

end B0174
