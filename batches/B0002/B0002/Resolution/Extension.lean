import B0002.Statements.Resolution

namespace B0002

open B0002.Statements

theorem mem_resolve {l : Lit} {c₁ c₂ : Clause} {x : Var} :
    l ∈ resolve c₁ c₂ x ↔ (l ∈ c₁ ∧ l ≠ (x, true)) ∨ (l ∈ c₂ ∧ l ≠ (x, false)) := by
  simp [resolve]

theorem resolve_sound {a : Var → Bool} {c₁ c₂ : Clause} {x : Var}
    (h1 : clauseHolds a c₁) (h2 : clauseHolds a c₂) : clauseHolds a (resolve c₁ c₂ x) := by
  simp only [clauseHolds, litHolds, mem_resolve] at *; grind

theorem resolutionSound : ResolutionSound := fun φ hd ⟨a, ha⟩ => by
  simpa [clauseHolds] using Derivable.rec (motive := fun c _ => clauseHolds a c)
    (fun hc => ha _ hc) (fun _ _ _ _ ih1 ih2 => resolve_sound ih1 ih2) hd

theorem extendEquisat : ExtendEquisat := by
  intro φ z l₁ l₂ hf h1 h2
  refine ⟨fun ⟨a, ha⟩ => ⟨a, fun c hc => ha c (List.mem_append_left _ hc)⟩, fun ⟨a, ha⟩ => ?_⟩
  refine ⟨Function.update a z (decide (a l₁.1 = l₁.2 ∧ a l₂.1 = l₂.2)), fun c hc => ?_⟩
  simp [extend, tseitin] at hc
  rcases hc with hc | rfl | rfl | rfl
  · exact (ha c hc).imp fun l ⟨hl, h⟩ => ⟨hl, (Function.update_of_ne (hf c hc l hl) _ a).trans h⟩
  all_goals
    simp [clauseHolds, litHolds, negLit, Function.update_apply, h1, h2, Bool.eq_not]
    grind

theorem extendRefutes : ExtendRefutes := fun φ z l₁ l₂ hf h1 h2 hd hs =>
  resolutionSound _ hd ((extendEquisat φ z l₁ l₂ hf h1 h2).2 hs)

end B0002
