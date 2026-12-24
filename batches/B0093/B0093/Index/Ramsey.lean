module

public import B0093.DecisionTrees
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0093

open Finset

variable {I S : Type}

def ConstantOn (c : Finset I → S) (r : ℕ) (V : Finset I) (σ : S) : Prop :=
  ∀ X ⊆ V, X.card = r → c X = σ

theorem constantOn_mono {c : Finset I → S} {r : ℕ} {V V' : Finset I} {σ : S}
    (h : ConstantOn c r V σ) (hV : V' ⊆ V) : ConstantOn c r V' σ :=
  fun X hX hc => h X (hX.trans hV) hc

theorem ramsey_induction_step [DecidableEq I] [Fintype S] (s r : ℕ)
    (ih : ∀ (c : Finset I → S) (m : ℕ) (U : Finset I), ramseyBound s r m ≤ U.card →
      ∃ V ⊆ U, V.card = m ∧ ∃ σ, ConstantOn c r V σ)
    (c : Finset I → S) (φ : ℕ) :
    ∀ (τ : S → ℕ), ∑ σ, τ σ ≤ φ → ∀ A : Finset I,
      (fun n => ramseyBound s r n + 1)^[φ] 0 ≤ A.card →
      ∃ σ, ∃ V ⊆ A, V.card = τ σ ∧ ConstantOn c (r + 1) V σ := by
  classical
  induction φ with
  | zero =>
    intro τ hτ A _
    refine ⟨c ∅, ∅, empty_subset _, ?_, ?_⟩
    · have := (sum_eq_zero_iff.mp (Nat.le_zero.mp hτ)) (c ∅) (mem_univ _)
      simp [this]
    · intro X hX hc
      rw [subset_empty.mp hX] at hc
      simp at hc
  | succ φ ihφ =>
    intro τ hτ A hA
    rw [Function.iterate_succ_apply'] at hA
    have hApos : 0 < A.card := by omega
    obtain ⟨x, hx⟩ := card_pos.mp hApos
    have hA' : ramseyBound s r ((fun n => ramseyBound s r n + 1)^[φ] 0) ≤ (A.erase x).card := by
      rw [card_erase_of_mem hx]
      omega
    obtain ⟨B, hBA, hBc, σ, hσ⟩ := ih (fun X => c (insert x X)) _ _ hA'
    by_cases hτσ : τ σ = 0
    · refine ⟨σ, ∅, empty_subset _, by simp [hτσ], ?_⟩
      intro X hX hc
      rw [subset_empty.mp hX] at hc
      simp at hc
    · set τ' := Function.update τ σ (τ σ - 1)
      have hτ' : ∑ σ', τ' σ' ≤ φ := by
        have h1 := sum_update_of_mem (mem_univ σ) τ (τ σ - 1)
        have h2 := add_sum_erase univ τ (mem_univ σ)
        rw [← sdiff_singleton_eq_erase] at h2
        simp only [τ'] at h1 ⊢
        omega
      obtain ⟨σ', V, hVB, hVc, hV⟩ := ihφ τ' hτ' B (by rw [hBc])
      have hVA : V ⊆ A := hVB.trans (hBA.trans (erase_subset _ _))
      by_cases hσσ : σ' = σ
      · subst hσσ
        have hxV : x ∉ V := fun h => notMem_erase x A (hBA (hVB h))
        refine ⟨σ', insert x V, insert_subset hx hVA, ?_, ?_⟩
        · rw [card_insert_of_notMem hxV, hVc]
          simp only [τ', Function.update_self]
          omega
        · intro X hX hc
          by_cases hxX : x ∈ X
          · have hsub : X.erase x ⊆ B := by
              intro y hy
              have := hX (mem_of_mem_erase hy)
              rcases mem_insert.mp this with rfl | hyV
              · exact absurd hy (notMem_erase _ _)
              · exact hVB hyV
            have := hσ (X.erase x) hsub (by rw [card_erase_of_mem hxX, hc]; rfl)
            simpa [insert_erase hxX] using this
          · have hXV : X ⊆ V := by
              intro y hy
              rcases mem_insert.mp (hX hy) with rfl | h
              · exact absurd hy hxX
              · exact h
            exact hV X hXV hc
      · refine ⟨σ', V, hVA, ?_, hV⟩
        rw [hVc]
        simp [τ', Function.update_of_ne hσσ]

theorem ramsey_extraction [DecidableEq I] [Fintype S] (s : ℕ) (hS : Fintype.card S ≤ s)
    (r : ℕ) :
    ∀ (c : Finset I → S) (m : ℕ) (U : Finset I), ramseyBound s r m ≤ U.card →
      ∃ V ⊆ U, V.card = m ∧ ∃ σ, ConstantOn c r V σ := by
  induction r with
  | zero =>
    intro c m U hU
    obtain ⟨V, hVU, hVc⟩ := exists_subset_card_eq (s := U) (n := m) hU
    refine ⟨V, hVU, hVc, c ∅, ?_⟩
    intro X _ hc
    rw [card_eq_zero.mp hc]
  | succ r ih =>
    intro c m U hU
    have hsum : ∑ _σ : S, m ≤ s * m := by
      rw [sum_const_nat (fun _ _ => rfl), card_univ]
      exact Nat.mul_le_mul_right _ hS
    obtain ⟨σ, V, hVU, hVc, hV⟩ :=
      ramsey_induction_step s r ih c (s * m) (fun _ => m) hsum U hU
    exact ⟨V, hVU, hVc, σ, hV⟩

def UniformUpTo (c : Finset I → S) (k : ℕ) (V : Finset I) : Prop :=
  ∀ r ≤ k, ∃ σ, ConstantOn c r V σ

theorem iterated_ramsey_extraction [DecidableEq I] [Fintype S] (s : ℕ)
    (hS : Fintype.card S ≤ s) (c : Finset I → S) (m : ℕ) (k : ℕ) :
    ∀ U : Finset I, iteratedRamseyBound s k m ≤ U.card →
      ∃ V ⊆ U, V.card = m ∧ UniformUpTo c k V := by
  induction k with
  | zero =>
    intro U hU
    obtain ⟨V, hVU, hVc⟩ := exists_subset_card_eq (s := U) (n := m) hU
    refine ⟨V, hVU, hVc, fun r hr => ⟨c ∅, ?_⟩⟩
    intro X _ hc
    rw [card_eq_zero.mp (by omega : X.card = 0)]
  | succ k ih =>
    intro U hU
    obtain ⟨W, hWU, hWc, σ, hσ⟩ := ramsey_extraction s hS (k + 1) c _ U hU
    obtain ⟨V, hVW, hVc, hV⟩ := ih W (by rw [hWc])
    refine ⟨V, hVW.trans hWU, hVc, fun r hr => ?_⟩
    rcases Nat.lt_or_ge r (k + 1) with h | h
    · exact hV r (by omega)
    · have : r = k + 1 := by omega
      subst this
      exact ⟨σ, constantOn_mono hσ hVW⟩

end B0093
