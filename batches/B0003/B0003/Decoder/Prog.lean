import B0003.Parity

namespace B0003

open Statements

theorem run_bind {α β : Type} (p : Prog α) (f : α → Prog β) (O : Oracle) (log : List QueryAnswer) :
    (p.bind f).run O log = (f (p.run O log).1).run O (p.run O log).2 := by
  induction p generalizing log with | ret => rfl | ask _ _ _ ih => exact ih _ _

theorem run_admissible {α : Type} (p : Prog α) {O : Oracle} (hO : Admissible O)
    (log : List QueryAnswer) :
    ∀ e ∈ (p.run O log).2, e ∈ log ∨ HalfRadiusAnswer e := by
  induction p generalizing log with
  | ret a => exact fun e he => .inl he
  | ask N G k ih =>
    intro e he
    have := hO log N G
    rcases ih _ _ e he with h | h
    · simp at h; grind
    · exact .inr h

theorem run_askAll (N : ℕ) {κ : Type} [DecidableEq κ] (g : κ → CNF) (l : List κ) (O : Oracle)
    (log : List QueryAnswer) :
    ∃ e, ((askAll N g l).run O log).2 = log ++ e ∧ e.length = l.length ∧
      (∀ k ∈ l, (⟨N, g k, ((askAll N g l).run O log).1 k⟩ : QueryAnswer) ∈ e) ∧
      (∀ ex ∈ e, ex.1 = N ∧ ∃ kk ∈ l, ex.2.1 = g kk) := by
  induction l generalizing log with
  | nil => exact ⟨[], by simp [askAll, Prog.run], rfl, by simp, by simp⟩
  | cons k ks ih =>
    obtain ⟨e, he, hl, hm, hq⟩ := ih (log ++ [⟨N, g k, O log N (g k)⟩])
    simp only [askAll, Prog.run, run_bind]
    refine ⟨⟨N, g k, O log N (g k)⟩ :: e, by simp [he], by simp [hl], fun k' hk' => ?_, ?_⟩
    · by_cases h : k' = k
      · simp [h]
      · simp [h, hm k' (by simpa [h] using hk')]
    · grind

end B0003
