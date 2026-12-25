module

public import B0079.Circulation.Square

@[expose] public section

namespace B0079

open B0073 Finset

namespace Subdivision

variable (N : Network) (L : ℕ)

abbrev Arc := N.E ⊕ N.S

abbrev Vertex := N.V ⊕ (Arc N × Fin L) ⊕ N.S

abbrev Segment := Arc N × Fin (L + 1)

def start : Arc N → Vertex N L
  | .inl e => .inl (N.ends e).1
  | .inr i => .inr (.inr i)

def finish : Arc N → Vertex N L
  | .inl e => .inl (N.ends e).2
  | .inr i => .inl (N.src i)

def segTail (σ : Segment N L) : Vertex N L :=
  if h : σ.2.val = 0 then start N L σ.1 else .inr (.inl (σ.1, ⟨σ.2.val - 1, by omega⟩))

def segHead (σ : Segment N L) : Vertex N L :=
  if h : σ.2.val < L then .inr (.inl (σ.1, ⟨σ.2.val, h⟩)) else finish N L σ.1

def collapse : Vertex N L → Vertex N L
  | .inr (.inr i) => .inl (N.snk i)
  | z => z

def gammaEnds (σ : Segment N L) : Vertex N L × Vertex N L :=
  (collapse N L (segTail N L σ), collapse N L (segHead N L σ))

def baseEnds : Arc N → N.V × N.V
  | .inl e => N.ends e
  | .inr i => (N.snk i, N.src i)

theorem isCycle_baseEnds {n : ℕ} {c : Fin (n + 1) → Arc N} {v : Fin (n + 1) → N.V}
    (h : IsCycle (baseEnds N) c v) : IsCycle N.augmentedEnds c v := by
  refine ⟨h.1, h.2.1, fun i => ?_⟩
  rcases h.2.2 i with h' | h'
  · cases hc : c i with
    | inl e => rw [hc] at h'; exact Or.inl h'
    | inr s =>
      rw [hc] at h'
      simp only [baseEnds, Prod.mk.injEq] at h'
      exact Or.inr (by simp [Network.augmentedEnds, h'.1, h'.2])
  · cases hc : c i with
    | inl e => rw [hc] at h'; exact Or.inr h'
    | inr s =>
      rw [hc] at h'
      simp only [baseEnds, Prod.mk.injEq] at h'
      exact Or.inl (by simp [Network.augmentedEnds, h'.1, h'.2])

def potential (π₀ : N.V → ℝ) (a₀ : Arc N) (r₀ : ℕ) (b : Arc N) (j : ℕ) : ℝ :=
  if b = a₀ then
    (if j ≤ r₀ then (L + 1) * π₀ (baseEnds N b).1 + j
      else (L + 1) * π₀ (baseEnds N b).2 - ((L + 1) - j))
  else (L + 1) * π₀ (baseEnds N b).1 + j * (π₀ (baseEnds N b).2 - π₀ (baseEnds N b).1)

def vertexPotential (π₀ : N.V → ℝ) (a₀ : Arc N) (r₀ : ℕ) : Vertex N L → ℝ
  | .inl v => (L + 1) * π₀ v
  | .inr (.inl (b, j)) => potential N L π₀ a₀ r₀ b (j.val + 1)
  | .inr (.inr _) => 0

theorem vertexPotential_tail (π₀ : N.V → ℝ) (a₀ : Arc N) (r₀ : ℕ) (σ : Segment N L) :
    vertexPotential N L π₀ a₀ r₀ (collapse N L (segTail N L σ)) =
      potential N L π₀ a₀ r₀ σ.1 σ.2.val := by
  obtain ⟨b, r⟩ := σ
  by_cases hr : r.val = 0
  · simp only [segTail, hr, dite_true]
    have hp : potential N L π₀ a₀ r₀ b 0 = (L + 1) * π₀ (baseEnds N b).1 := by
      simp [potential]
    rw [hp]
    cases b <;> simp [start, collapse, vertexPotential, baseEnds]
  · simp only [segTail, hr, dite_false, collapse, vertexPotential]
    congr 1
    omega

theorem vertexPotential_head (π₀ : N.V → ℝ) (a₀ : Arc N) {r₀ : ℕ} (hr₀ : r₀ ≤ L)
    (σ : Segment N L) :
    vertexPotential N L π₀ a₀ r₀ (collapse N L (segHead N L σ)) =
      potential N L π₀ a₀ r₀ σ.1 (σ.2.val + 1) := by
  obtain ⟨b, r⟩ := σ
  by_cases hr : r.val < L
  · simp only [segHead, hr, dite_true, collapse, vertexPotential]
  · have hrL : r.val = L := by omega
    simp only [segHead, hr, dite_false]
    have hp : potential N L π₀ a₀ r₀ b (r.val + 1) = (L + 1) * π₀ (baseEnds N b).2 := by
      simp only [potential, hrL]
      split_ifs with h1 h2
      · omega
      · push_cast
        ring
      · push_cast
        ring
    rw [hp]
    cases b <;> simp [finish, collapse, vertexPotential, baseEnds]

theorem hasPotentialProperty_gammaEnds (h₀ : HasPotentialProperty (baseEnds N) 6) :
    HasPotentialProperty (gammaEnds N L) (6 * (L + 1)) := by
  rintro ⟨a₀, r₀⟩
  obtain ⟨π₀, hπ₀, hπ⟩ := h₀ a₀
  have hr₀ : r₀.val ≤ L := Nat.lt_succ_iff.1 r₀.2
  refine ⟨vertexPotential N L π₀ a₀ r₀.val, ?_, fun σ hσ => ?_⟩
  · simp only [gammaEnds]
    rw [vertexPotential_tail, vertexPotential_head N L π₀ a₀ hr₀]
    simp only [potential, eq_self, ite_true, le_refl]
    rw [ite_eq_right (by omega)]
    push_cast
    have h5 : ((L : ℝ) + 1) * (π₀ (baseEnds N a₀).1 - π₀ (baseEnds N a₀).2) =
        ((L : ℝ) + 1) * (6 - 1) := by rw [hπ₀]
    linarith
  · obtain ⟨b, r⟩ := σ
    simp only [gammaEnds]
    rw [vertexPotential_tail, vertexPotential_head N L π₀ a₀ hr₀]
    simp only [potential]
    by_cases hb : b = a₀
    · subst hb
      have hr : r ≠ r₀ := fun h => hσ (by rw [h])
      have hr' : r.val ≠ r₀.val := fun h => hr (Fin.ext h)
      simp only [eq_self, ite_true]
      by_cases h1 : r.val + 1 ≤ r₀.val
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
        push_cast
        rw [abs_le]
        constructor <;> linarith
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
        push_cast
        rw [abs_le]
        constructor <;> linarith
    · simp only [ite_eq_right hb]
      have := hπ b hb
      push_cast
      have e : (L + 1) * π₀ (baseEnds N b).1 + (r.val + 1) * (π₀ (baseEnds N b).2 -
          π₀ (baseEnds N b).1) - ((L + 1) * π₀ (baseEnds N b).1 + r.val *
          (π₀ (baseEnds N b).2 - π₀ (baseEnds N b).1)) =
          π₀ (baseEnds N b).2 - π₀ (baseEnds N b).1 := by ring
      rw [e]
      exact this

end Subdivision

end B0079
