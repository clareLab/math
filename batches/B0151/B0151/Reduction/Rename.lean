module

public import B0040.Statements.Basic

@[expose] public section

namespace B0040

namespace LinCons

variable {V W U : Type} {m : ℕ}

def map (e : V → W) : LinCons V m → LinCons W m
  | .zero x => .zero (e x)
  | .tri x y z c => .tri (e x) (e y) (e z) c

theorem holds_map {G : Type*} [Group G] (e : V → W) (X : W → G) (j : G) (c : LinCons V m) :
    (c.map e).Holds X j ↔ c.Holds (fun v => X (e v)) j := by
  cases c <;> rfl

theorem map_map (e : V → W) (f : W → U) (c : LinCons V m) :
    (c.map e).map f = c.map fun v => f (e v) := by
  cases c <;> rfl

theorem map_id' (c : LinCons V m) : c.map (fun v => v) = c := by
  cases c <;> rfl

end LinCons

end B0040

namespace B0151

open B0040

namespace LinList

variable {m : ℕ} {L L' : LinList m}

theorem isOpSol_of_rename (e : L.V ≃ L'.V) (h : ∀ c' ∈ L'.cons, ∃ c ∈ L.cons, c.map e = c')
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : L.V → unitary (H →L[ℂ] H)} (hX : L.IsOpSol X) : L'.IsOpSol fun v => X (e.symm v) := by
  refine ⟨fun v => hX.1 _, fun c' hc' => ?_⟩
  obtain ⟨c, hc, rfl⟩ := h c' hc'
  rw [LinCons.holds_map]
  simpa using hX.2 c hc

theorem hasOpSol_of_rename (e : L.V ≃ L'.V) (h : ∀ c' ∈ L'.cons, ∃ c ∈ L.cons, c.map e = c')
    (hL : L.HasOpSol) : L'.HasOpSol := by
  obtain ⟨H, _, _, _, _, X, hX⟩ := hL
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, _,
    isOpSol_of_rename e h hX⟩

theorem hasFinOpSol_of_rename (e : L.V ≃ L'.V) (h : ∀ c' ∈ L'.cons, ∃ c ∈ L.cons, c.map e = c')
    (hL : L.HasFinOpSol) : L'.HasFinOpSol := by
  obtain ⟨H, _, _, _, _, _, X, hX⟩ := hL
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    isOpSol_of_rename e h hX⟩

theorem hasOpSol_iff_of_rename (e : L.V ≃ L'.V) (h₁ : ∀ c ∈ L.cons, c.map e ∈ L'.cons)
    (h₂ : ∀ c' ∈ L'.cons, ∃ c ∈ L.cons, c.map e = c') :
    (L.HasOpSol ↔ L'.HasOpSol) ∧ (L.HasFinOpSol ↔ L'.HasFinOpSol) := by
  have h₃ : ∀ c ∈ L.cons, ∃ c' ∈ L'.cons, c'.map e.symm = c := fun c hc =>
    ⟨c.map e, h₁ c hc, by
      rw [LinCons.map_map]
      simp only [Equiv.symm_apply_apply]
      exact LinCons.map_id' c⟩
  exact ⟨⟨hasOpSol_of_rename e h₂, hasOpSol_of_rename e.symm h₃⟩,
    ⟨hasFinOpSol_of_rename e h₂, hasFinOpSol_of_rename e.symm h₃⟩⟩

end LinList

end B0151
