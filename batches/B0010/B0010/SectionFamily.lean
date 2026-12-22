module

public import B0010.Procedure
public import Mathlib.Data.Int.GCD

@[expose] public section

namespace B0010

open B0010.Statements

variable {n : ℕ}

theorem subfamily_rounds_of_chain {F : CNF n} {k d : ℕ} (A : ℕ → Family n)
    (start : Subfamily (A 0) (localHom F k))
    (cons : ∀ r, r ≤ d → Consistent k (A r))
    (nest : ∀ r, r < d → Subfamily (A (r + 1)) (A r))
    (ext : ∀ r, r < d → ∀ U s, A (r + 1) U s → IntegerExtendable k (A r) U s) :
    ∀ r, r ≤ d → Subfamily (A r) (rounds F k r) := by
  intro r
  induction r with
  | zero =>
    intro h
    exact sub_rounds_zero start (cons 0 h)
  | succ r ih =>
    intro h
    have old := ih (by omega)
    exact sub_rounds_succ (fun U s hs => old U s (nest r (by omega) U s hs)) (cons _ h)
      fun U s hs => integerExtendable_mono old (ext r (by omega) U s hs)

theorem not_rejectsWithin_of_chain {F : CNF n} {k d : ℕ} (A : ℕ → Family n)
    (start : Subfamily (A 0) (localHom F k))
    (cons : ∀ r, r ≤ d → Consistent k (A r))
    (nest : ∀ r, r < d → Subfamily (A (r + 1)) (A r))
    (ext : ∀ r, r < d → ∀ U s, A (r + 1) U s → IntegerExtendable k (A r) U s)
    (hne : ∃ U s, A d U s) : ¬ RejectsWithin F k d := by
  intro hrej
  obtain ⟨U, s, hs⟩ := hne
  exact hrej U s (subfamily_rounds_of_chain A start cons nest ext d le_rfl U s hs)

structure SectionFamily (S : Family n) (k : ℕ) (C : Finset (Fin n)) (s : Partial C) (m : ℕ) where
  view : (U : Finset (Fin n)) → Fin m → Partial U
  supported : ∀ U, U.card ≤ k → ∀ r, S U (view U r)
  pinned : ∀ r, view C r = s
  transport : ∀ (U W : Finset (Fin n)) (h : U ⊆ W), W.card ≤ k →
    ∃ e : Fin m ≃ Fin m, ∀ r, view U r = restrict h (view W (e r))

namespace SectionFamily

variable {S : Family n} {k : ℕ} {C : Finset (Fin n)} {s : Partial C} {m : ℕ}

def counts (A : SectionFamily S k C s m) : System n :=
  fun U t => if U.card ≤ k then ∑ r : Fin m, if A.view U r = t then 1 else 0 else 0

theorem counts_of_card (A : SectionFamily S k C s m) {U : Finset (Fin n)} (hU : U.card ≤ k)
    (t : Partial U) : A.counts U t = ∑ r : Fin m, if A.view U r = t then 1 else 0 := by
  unfold counts
  rw [ite_eq_left hU]

theorem counts_eval (A : SectionFamily S k C s m) {U : Finset (Fin n)} (hU : U.card ≤ k)
    (g : Partial U → ℤ) : ∑ t, A.counts U t * g t = ∑ r : Fin m, g (A.view U r) := by
  simp only [A.counts_of_card hU, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [ite_mul]

theorem counts_supported (A : SectionFamily S k C s m) : Supported S A.counts := by
  intro U t ht
  unfold counts at ht
  by_cases hU : U.card ≤ k
  · rw [ite_eq_left hU] at ht
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    by_cases e : A.view U r = t
    · rw [← e]
      exact A.supported U hU r
    · rw [ite_eq_right e] at hr
      exact absurd rfl hr
  · rw [ite_eq_right hU] at ht
    exact absurd rfl ht

theorem counts_pinned (A : SectionFamily S k C s m) (hC : C.card ≤ k) (t : Partial C) :
    A.counts C t = if t = s then (m : ℤ) else 0 := by
  rw [A.counts_of_card hC]
  simp only [A.pinned]
  by_cases e : t = s
  · subst e
    simp
  · rw [ite_eq_right e]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [ite_eq_right (fun h => e h.symm)]

theorem counts_compatible (A : SectionFamily S k C s m) : Compatible k A.counts := by
  intro U W h hW
  have hU : U.card ≤ k := (Finset.card_le_card h).trans hW
  funext u
  obtain ⟨e, he⟩ := A.transport U W h hW
  rw [marginal_eq, A.counts_eval hW (fun w => if restrict h w = u then 1 else 0),
    A.counts_of_card hU]
  rw [← Equiv.sum_comp e (fun r => if restrict h (A.view W r) = u then (1 : ℤ) else 0)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [he r]

end SectionFamily

theorem integerExtendable_of_sectionFamilies {S : Family n} {k : ℕ} {C : Finset (Fin n)}
    {s : Partial C} {m m' : ℕ} (hC : C.card ≤ k) (A : SectionFamily S k C s m)
    (A' : SectionFamily S k C s m') (h : Nat.Coprime m m') : IntegerExtendable k S C s := by
  have hb : (m : ℤ) * m.gcdA m' + (m' : ℤ) * m.gcdB m' = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, h.gcd_eq_one]
    rfl
  have hc : Compatible k (fun U => (fun t => m.gcdA m' * A.counts U t) +
      (fun t => m.gcdB m' * A'.counts U t)) :=
    (A.counts_compatible.const_mul _).add (A'.counts_compatible.const_mul _)
  refine integerExtendable_of_inclusions _ ?_ ?_ hc
  · intro U t ht
    by_cases h1 : A.counts U t = 0
    · have h2 : A'.counts U t ≠ 0 := by
        intro h2
        apply ht
        simp [h1, h2]
      exact A'.counts_supported U t h2
    · exact A.counts_supported U t h1
  · intro t
    simp only [Pi.add_apply, A.counts_pinned hC, A'.counts_pinned hC]
    by_cases e : t = s
    · simp only [ite_eq_left e]
      rw [← hb]
      ring
    · simp [ite_eq_right e]

end B0010
