module

public import Mathlib

@[expose] public section

noncomputable section

namespace B0001.CL

open Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

def popsOn (k : K) : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => popsOn k q
  | .peek k' _ q => popsOn k q + (if k' = k then 1 else 0)
  | .pop k' _ q => popsOn k q + (if k' = k then 1 else 0)
  | .load _ q => popsOn k q
  | .branch _ q₁ q₂ => max (popsOn k q₁) (popsOn k q₂)
  | .goto _ => 0
  | .halt => 0

def win (w : K → ℕ) (S : ∀ k, List (Γ k)) : ∀ k, List (Γ k) := fun k => (S k).take (w k)

theorem win_push (w : K → ℕ) (S : ∀ k, List (Γ k)) (k : K) (a : Γ k) :
    win (Function.update w k (w k + 1)) (Function.update S k (a :: S k)) =
      Function.update (win w S) k (a :: (win w S) k) := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [win]
  · simp [win, Function.update_of_ne h]

theorem win_pop (w : K → ℕ) (S : ∀ k, List (Γ k)) (k : K) (hk : 1 ≤ w k) :
    win (Function.update w k (w k - 1)) (Function.update S k (S k).tail) =
      Function.update (win w S) k ((win w S) k).tail := by
  funext k'
  by_cases h : k' = k
  · subst h
    simp only [win, Function.update_self]
    rw [List.tail_take_eq_take_tail]
  · simp [win, Function.update_of_ne h]

omit [DecidableEq K] in
theorem head_win (w : K → ℕ) (S : ∀ k, List (Γ k)) (k : K) (hk : 1 ≤ w k) :
    ((win w S) k).head? = (S k).head? := by
  simp only [win]
  cases hS : S k with
  | nil => simp
  | cons a l =>
      obtain ⟨n, hn⟩ : ∃ n, w k = n + 1 := ⟨w k - 1, by omega⟩
      rw [hn]; simp

theorem stepAux_window : ∀ (q : TM2.Stmt Γ Λ σ) (w : K → ℕ), (∀ k, popsOn k q ≤ w k) →
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
    TM2.stepAux q v S =
      ⟨(TM2.stepAux q v (win w S)).l, (TM2.stepAux q v (win w S)).var,
        fun k => (TM2.stepAux q v (win w S)).stk k ++ (S k).drop (w k)⟩
  | .push k f q, w, hw, v, S => by
      have ih := stepAux_window q (Function.update w k (w k + 1)) (by
        intro k'
        by_cases h : k' = k
        · subst h; simp only [Function.update_self]; have := hw k'; simp [popsOn] at this; omega
        · rw [Function.update_of_ne h]; have := hw k'; simpa [popsOn] using this)
        v (Function.update S k (f v :: S k))
      simp only [TM2.stepAux]
      rw [ih, win_push]
      grind
  | .peek k f q, w, hw, v, S => by
      have hk : 1 ≤ w k := by have := hw k; simp [popsOn] at this; omega
      have ih := stepAux_window q w (fun k' => le_trans (by simp [popsOn]) (hw k'))
        (f v (S k).head?) S
      simp only [TM2.stepAux]
      rw [ih, head_win w S k hk]
  | .pop k f q, w, hw, v, S => by
      have hk : 1 ≤ w k := by have := hw k; simp [popsOn] at this; omega
      have ih := stepAux_window q (Function.update w k (w k - 1)) (by
        intro k'
        by_cases h : k' = k
        · subst h; simp only [Function.update_self]; have := hw k'; simp [popsOn] at this; omega
        · rw [Function.update_of_ne h]; have := hw k'; simp [popsOn, Ne.symm h] at this; exact this)
        (f v (S k).head?) (Function.update S k (S k).tail)
      simp only [TM2.stepAux]
      rw [ih, win_pop w S k hk, head_win w S k hk]
      congr 1
      funext k'
      by_cases h : k' = k
      all_goals aesop
  | .load f q, w, hw, v, S => by
      have ih := stepAux_window q w (fun k' => by simpa [popsOn] using hw k') (f v) S
      simp_all
  | .branch f q₁ q₂, w, hw, v, S => by
      simp only [TM2.stepAux]
      cases f v
      · exact stepAux_window q₂ w (fun k' => le_trans (le_max_right _ _) (hw k')) v S
      · exact stepAux_window q₁ w (fun k' => le_trans (le_max_left _ _) (hw k')) v S
  | .goto f, w, hw, v, S => by
      simp only [TM2.stepAux, win]
      simp
  | .halt, w, hw, v, S => by
      simp only [TM2.stepAux, win]
      simp

end B0001.CL
