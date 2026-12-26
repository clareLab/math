module

public import B0046.Rank

@[expose] public section

namespace B0137

open B0046

variable {n : ℕ}

theorem stable_of_step_finrank {k : ℕ} (Φ : Family n → Family n)
    (hsub : ∀ T, Subfamily (Φ T) (integerFilter k T))
    (hfix : ∀ T, (∀ U s, Φ T U s → IntegerExtendable k (Φ T) U s) → Φ (Φ T) = Φ T)
    (S : ℕ → Family n) (hS : ∀ r, S (r + 1) = Φ (S r)) :
    ∀ r, Module.finrank ℚ (momentSpan k (S 0)) + 1 ≤ r →
      S r = S (Module.finrank ℚ (momentSpan k (S 0)) + 1) := by
  set d := Module.finrank ℚ (momentSpan k (S 0))
  have hdec : ∀ r, Subfamily (S (r + 1)) (S r) := fun r U s h => by
    rw [hS] at h
    exact (hsub (S r) U s h).1
  have hstep : ∀ r, S (r + 1 + 1) ≠ S (r + 1) →
      Module.finrank ℚ (momentSpan k (S (r + 1))) <
        Module.finrank ℚ (momentSpan k (S r)) := by
    intro r hne
    apply Submodule.finrank_lt_finrank_of_lt
    apply momentSpan_lt (hdec r)
    intro hL
    apply hne
    rw [hS (r + 1), hS r]
    apply hfix
    intro U s hs
    rw [← hS r] at hs ⊢
    exact integerExtendable_lift hL hs (hsub (S r) U s (hS r ▸ hs)).2
  have hex : ∃ r₀, r₀ ≤ d + 1 ∧ S (r₀ + 1) = S r₀ := by
    by_contra hno
    push Not at hno
    have key : ∀ m, m ≤ d + 1 → Module.finrank ℚ (momentSpan k (S m)) + m ≤ d := by
      intro m
      induction m with
      | zero => intro _; simp [d]
      | succ m ih =>
        intro hm
        have h1 := hstep m (hno (m + 1) hm)
        have h2 := ih (by omega)
        omega
    have h3 := key (d + 1) le_rfl
    omega
  obtain ⟨r₀, h2, h3⟩ := hex
  have hconst : ∀ r, r₀ ≤ r → S r = S r₀ := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => rfl
    | succ m _ ih => rw [hS, ih, ← hS, h3]
  intro r hr
  rw [hconst r (by omega), hconst (d + 1) h2]

theorem stable_from {k : ℕ} (Φ : Family n → Family n)
    (hsub : ∀ T, Subfamily (Φ T) (integerFilter k T))
    (hfix : ∀ T, (∀ U s, Φ T U s → IntegerExtendable k (Φ T) U s) → Φ (Φ T) = Φ T)
    (S : ℕ → Family n) (hS : ∀ r, S (r + 1) = Φ (S r)) (j : ℕ) :
    ∀ r, j + Module.finrank ℚ (momentSpan k (S j)) + 1 ≤ r →
      S r = S (j + Module.finrank ℚ (momentSpan k (S j)) + 1) := by
  intro r hr
  have h := stable_of_step_finrank Φ hsub hfix (fun m => S (j + m)) (fun m => hS (j + m))
    (r - j) (by simp only [Nat.add_zero]; omega)
  simp only [Nat.add_zero] at h
  rw [Nat.add_sub_cancel' (by omega)] at h
  rw [h]
  congr 1

end B0137
