module

public import B0176.Valuation.IteratedFilter

@[expose] public section

noncomputable section

namespace B0176.Series

open Function

universe u w

variable {K : Type u} [Field K] {X : Type w} {r : ℕ} {N : ℕ}

def SeparatelyAffine (N : ℕ) (f : LiftFamily K X r → K) : Prop :=
  (∀ x y, (∀ i n, n < N → x i n = y i n) → f x = f y) ∧
  ∀ (i : Fin r) (x : LiftFamily K X r) (s t : ℕ → Column K X r) (n : ℕ),
    (∀ m, m ≠ n → s m = t m) → ∀ a : K,
      f (update x i (s + a • (t - s))) =
        f (update x i s) + a * (f (update x i t) - f (update x i s))

variable {f g : LiftFamily K X r → K}

theorem separatelyAffine_const (a : K) :
    SeparatelyAffine N (fun _ : LiftFamily K X r => a) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp⟩

theorem SeparatelyAffine.sub (hf : SeparatelyAffine N f) (hg : SeparatelyAffine N g) :
    SeparatelyAffine N (fun x => f x - g x) := by
  refine ⟨fun x y h => congrArg₂ (· - ·) (hf.1 x y h) (hg.1 x y h), fun i x s t n h a => ?_⟩
  dsimp only
  rw [hf.2 i x s t n h, hg.2 i x s t n h]
  ring

theorem SeparatelyAffine.succ (hf : SeparatelyAffine N f) : SeparatelyAffine (N + 1) f :=
  ⟨fun x y h => hf.1 x y (fun i n hn => h i n (Nat.lt_succ_of_lt hn)), hf.2⟩

theorem SeparatelyAffine.update (hf : SeparatelyAffine N f) (j : Fin r)
    (z : ℕ → Column K X r) : SeparatelyAffine N (fun x => f (Function.update x j z)) := by
  refine ⟨fun x y h => hf.1 _ _ (fun i n hn => ?_), fun i x s t n h a => ?_⟩
  · by_cases hi : i = j
    · simp [hi]
    · simp only [Function.update_of_ne hi]
      exact h i n hn
  · by_cases hi : i = j
    · subst i
      simp
    · simp only [Function.update_comm hi]
      exact hf.2 i _ s t n h a

theorem SeparatelyAffine.mul_entry (hf : SeparatelyAffine N f) (j : Fin r)
    (p : Fin r × List X) : SeparatelyAffine (N + 1) (fun x => x j N p * f x) := by
  refine ⟨fun x y h => ?_, fun i x s t n h a => ?_⟩
  · dsimp only
    rw [h j N (Nat.lt_succ_self _), hf.succ.1 x y h]
  · dsimp only
    have he := hf.2 i x s t n h a
    rw [he]
    by_cases hij : j = i
    · subst j
      simp only [Function.update_self]
      by_cases hn : N = n
      · subst n
        have hst : f (Function.update x i s) = f (Function.update x i t) := by
          refine hf.1 _ _ (fun k m hm => ?_)
          by_cases hki : k = i
          · subst k
            simp only [Function.update_self]
            exact h m hm.ne
          · rw [Function.update_of_ne hki, Function.update_of_ne hki]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hst]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h N hn]
        ring
    · simp only [Function.update_of_ne hij]
      ring

end B0176.Series
