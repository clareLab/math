module

public import B0105.Multilinear.Propagation

@[expose] public section

namespace B0105

open B0057

open Finset Function
open scoped Classical

variable {K : Type*} [Field K] {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module K V]

theorem exists_dual_points {S : Finset ι} (hS : S.Nonempty) {t : ℕ}
    {ρ : Fin t → (ι → V) → K} (hρ : ∀ i, IsMultilinear K S (ρ i)) (Ω : Set (ι → V))
    (hΩ : ∀ x ∈ Ω, ∀ c ∈ S, ∀ a : K, update x c (a • x c) ∈ Ω) :
    ∃ T : Finset (Fin t), (∀ x ∈ Ω, (∀ i ∈ T, ρ i x = 0) → ∀ i, ρ i x = 0) ∧
      ∀ i ∈ T, ∃ y ∈ Ω, ∀ i' ∈ T, ρ i' y = if i = i' then 1 else 0 := by
  obtain ⟨c, hc⟩ := hS
  have key : ∀ n, ∀ T : Finset (Fin t), T.card = n →
      (∀ x ∈ Ω, (∀ i ∈ T, ρ i x = 0) → ∀ i, ρ i x = 0) →
      ∃ T' : Finset (Fin t), (∀ x ∈ Ω, (∀ i ∈ T', ρ i x = 0) → ∀ i, ρ i x = 0) ∧
        ∀ i ∈ T', ∃ y ∈ Ω, ∀ i' ∈ T', ρ i' y = if i = i' then 1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hT hP
      by_cases h : ∀ i ∈ T, ∃ y ∈ Ω, ∀ i' ∈ T, ρ i' y = if i = i' then 1 else 0
      · exact ⟨T, hP, h⟩
      push Not at h
      obtain ⟨i, hi, hno⟩ := h
      have hlt : (T.erase i).card < n := by
        rw [card_erase_of_mem hi, ← hT]
        have := card_pos.2 ⟨i, hi⟩
        omega
      refine ih (T.erase i).card hlt (T.erase i) rfl fun x hx hx0 => hP x hx fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        by_contra ha
        set y := update x c ((ρ j x)⁻¹ • x c)
        obtain ⟨i', hi', hne⟩ := hno y (hΩ x hx c hc _)
        have hy : ρ i' y = (ρ j x)⁻¹ * ρ i' x := (hρ i').apply_update_smul_self hc x _
        by_cases hii : j = i'
        · subst hii
          rw [hy, inv_mul_cancel₀ ha] at hne
          simp at hne
        · rw [hy, hx0 i' (mem_erase.2 ⟨Ne.symm hii, hi'⟩), mul_zero] at hne
          simp [hii] at hne
      · exact hx0 j (mem_erase.2 ⟨hji, hj⟩)
  exact key _ univ rfl fun x _ h i => h i (mem_univ i)

end B0105
