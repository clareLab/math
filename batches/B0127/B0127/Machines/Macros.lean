module

public import B0127.Machines.Structured

@[expose] public section

namespace B0127.Machines

theorem Eval.det {p : Prog} {u v w : ℕ → ℕ} (h₁ : Eval p u v) (h₂ : Eval p u w) : v = w := by
  induction h₁ generalizing w with
  | inc r v => cases h₂; rfl
  | dec r v => cases h₂; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      obtain rfl := ih₁ h₁'
      exact ih₂ h₂'
  | loopZero hv =>
    cases h₂ with
    | loopZero _ => rfl
    | loopStep hu _ _ => exact absurd hv hu
  | loopStep hu _ _ ih₁ ih₂ =>
    cases h₂ with
    | loopZero hv => exact absurd hv hu
    | loopStep _ h₁' h₂' =>
      obtain rfl := ih₁ h₁'
      exact ih₂ h₂'

namespace Prog

def clear (r : ℕ) : Prog := .loop r (.dec r)

def move (r s : ℕ) : Prog := .loop r (.seq (.dec r) (.inc s))

def copy (r s t : ℕ) : Prog := .seq (.loop r (.seq (.dec r) (.seq (.inc s) (.inc t)))) (move t r)

def seqAll (z : ℕ) : List Prog → Prog
  | [] => clear z
  | p :: L => .seq p (seqAll z L)

end Prog

theorem eval_clear (r : ℕ) : ∀ (k : ℕ) (v : ℕ → ℕ), v r = k →
    Eval (Prog.clear r) v (Function.update v r 0) := by
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [← hv, Function.update_eq_self]
    exact Eval.loopZero hv
  | succ k ih =>
    intro v hv
    have h := ih (Function.update v r (v r - 1)) (by simp [hv])
    rw [Function.update_idem] at h
    exact Eval.loopStep (by omega) (Eval.dec r v) h

theorem eval_clear_of_eq_zero {r : ℕ} {v : ℕ → ℕ} (h : v r = 0) : Eval (Prog.clear r) v v :=
  Eval.loopZero h

theorem eval_move {r s : ℕ} (hrs : r ≠ s) : ∀ (k : ℕ) (v : ℕ → ℕ), v r = k →
    Eval (Prog.move r s) v (Function.update (Function.update v s (v s + v r)) r 0) := by
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [hv, Nat.add_zero, Function.update_eq_self, ← hv, Function.update_eq_self]
    exact Eval.loopZero hv
  | succ k ih =>
    intro v hv
    set v₁ := Function.update v r (v r - 1)
    set v₂ := Function.update v₁ s (v₁ s + 1)
    have h₂ : v₂ r = k := by simp [v₂, v₁, Function.update_of_ne hrs, hv]
    have h := ih v₂ h₂
    have e : Function.update (Function.update v₂ s (v₂ s + v₂ r)) r 0 =
        Function.update (Function.update v s (v s + v r)) r 0 := by
      funext t
      by_cases htr : t = r
      · subst htr
        simp
      · by_cases hts : t = s
        · subst hts
          simp [v₂, v₁, Function.update_of_ne (Ne.symm hrs), Function.update_of_ne hrs, hv]
          omega
        · simp [v₂, v₁, Function.update_of_ne htr, Function.update_of_ne hts]
    rw [e] at h
    exact Eval.loopStep (by omega) (Eval.seq (Eval.dec r v) (Eval.inc s v₁)) h

theorem eval_copy {r s t : ℕ} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) {v : ℕ → ℕ}
    (ht : v t = 0) : Eval (Prog.copy r s t) v (Function.update v s (v s + v r)) := by
  have first : ∀ (k : ℕ) (u : ℕ → ℕ), u r = k →
      Eval (.loop r (.seq (.dec r) (.seq (.inc s) (.inc t)))) u
        (Function.update (Function.update (Function.update u s (u s + u r)) t (u t + u r))
          r 0) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      rw [hu, Nat.add_zero, Nat.add_zero, Function.update_eq_self, Function.update_eq_self, ← hu,
        Function.update_eq_self]
      exact Eval.loopZero hu
    | succ k ih =>
      intro u hu
      set u₁ := Function.update u r (u r - 1)
      set u₂ := Function.update u₁ s (u₁ s + 1)
      set u₃ := Function.update u₂ t (u₂ t + 1)
      have h₃ : u₃ r = k := by
        simp [u₃, u₂, u₁, Function.update_of_ne hrs, Function.update_of_ne hrt, hu]
      have h := ih u₃ h₃
      have e : Function.update (Function.update (Function.update u₃ s (u₃ s + u₃ r)) t
          (u₃ t + u₃ r)) r 0 =
          Function.update (Function.update (Function.update u s (u s + u r)) t (u t + u r))
            r 0 := by
        funext x
        by_cases hxr : x = r
        · subst hxr
          simp
        · by_cases hxt : x = t
          · subst hxt
            simp [u₃, u₂, u₁, Function.update_of_ne hxr, Function.update_of_ne (Ne.symm hst),
              Function.update_of_ne hrs,
              Function.update_of_ne hrt, hu]
            omega
          · by_cases hxs : x = s
            · subst hxs
              simp [u₃, u₂, u₁, Function.update_of_ne hxr, Function.update_of_ne hst,
                Function.update_of_ne hrs,
                Function.update_of_ne hrt, hu]
              omega
            · simp [u₃, u₂, u₁, Function.update_of_ne hxr, Function.update_of_ne hxt,
                Function.update_of_ne hxs]
      rw [e] at h
      exact Eval.loopStep (by omega)
        (Eval.seq (Eval.dec r u) (Eval.seq (Eval.inc s u₁) (Eval.inc t u₂))) h
  have h₁ := first (v r) v rfl
  set w := Function.update (Function.update (Function.update v s (v s + v r)) t (v t + v r)) r 0
  have hwt : w t = v r := by
    simp [w, Function.update_of_ne (Ne.symm hrt), ht]
  have h₂ := eval_move (Ne.symm hrt) (w t) w rfl
  have e : Function.update (Function.update w r (w r + w t)) t 0 =
      Function.update v s (v s + v r) := by
    funext x
    by_cases hxt : x = t
    · subst hxt
      simp [Function.update_of_ne (Ne.symm hst), ht]
    · by_cases hxr : x = r
      · subst hxr
        simp [w, Function.update_of_ne hrt, Function.update_of_ne hrs, hwt]
      · by_cases hxs : x = s
        · subst hxs
          simp [w, Function.update_of_ne hxt, Function.update_of_ne hxr]
        · simp [w, Function.update_of_ne hxt, Function.update_of_ne hxr,
            Function.update_of_ne hxs]
  rw [e] at h₂
  exact Eval.seq h₁ h₂

end B0127.Machines
