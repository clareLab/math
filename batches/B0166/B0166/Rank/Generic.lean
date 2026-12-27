module

public import B0166.Rank.Line

@[expose] public section

noncomputable section

namespace B0166

open Finset Module

variable {F V E W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup E] [Module F E]
  [AddCommGroup W] [Module F W]

def IsLineFamily (M : V → E →ₗ[F] W) : Prop :=
  ∀ v w : V, ∃ (L : ℕ → E →ₗ[F] W) (K : ℕ), 0 < K ∧ ∀ t : F, M (v + t • w) = lineFamily L K t

def maxRankSet (M : V → E →ₗ[F] W) : Set V :=
  {v | ∀ w, finrank F (LinearMap.range (M w)) ≤ finrank F (LinearMap.range (M v))}

variable (F) in
def LineOpen (O : Set V) : Prop := ∀ v ∈ O, ∀ w : V, {t : F | v + t • w ∉ O}.Finite

omit [Module F V] in
theorem maxRankSet_nonempty [FiniteDimensional F W] (M : V → E →ₗ[F] W) :
    (maxRankSet M).Nonempty := by
  by_contra hne
  have hlt : ∀ v, ∃ w, finrank F (LinearMap.range (M v)) < finrank F (LinearMap.range (M w)) := by
    intro v
    by_contra h
    push Not at h
    exact hne ⟨v, h⟩
  have hk : ∀ k : ℕ, ∃ v, k ≤ finrank F (LinearMap.range (M v)) := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ := hlt v
      exact ⟨w, by omega⟩
  obtain ⟨v, hv⟩ := hk (finrank F W + 1)
  have := Submodule.finrank_le (LinearMap.range (M v))
  omega

theorem lineOpen_maxRankSet [FiniteDimensional F W] {M : V → E →ₗ[F] W} (hM : IsLineFamily M) :
    LineOpen F (maxRankSet M) := by
  intro v hv w
  obtain ⟨L, K, hK, hL⟩ := hM v w
  have h0 : M v = L 0 := by
    have := hL 0
    rwa [zero_smul, add_zero, lineFamily_zero L hK] at this
  refine (finite_rank_lt L hK).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq] at ht ⊢
  rw [← hL t, ← h0]
  by_contra hle
  push Not at hle
  exact ht fun u => (hv u).trans hle

omit [AddCommGroup V] [Module F V] in
theorem maxRankSet_rank_le {M : V → E →ₗ[F] W} {v : V} (hv : v ∈ maxRankSet M) (w : V) :
    finrank F (LinearMap.range (M w)) ≤ finrank F (LinearMap.range (M v)) := hv w

theorem LineOpen.inter {O₁ O₂ : Set V} (h₁ : LineOpen F O₁) (h₂ : LineOpen F O₂) :
    LineOpen F (O₁ ∩ O₂) := fun v hv w =>
  ((h₁ v hv.1 w).union (h₂ v hv.2 w)).subset fun t ht => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact ht ⟨h.1, h.2⟩

theorem LineOpen.inter_nonempty [Infinite F] {O₁ O₂ : Set V} (h₁ : LineOpen F O₁)
    (h₂ : LineOpen F O₂) (n₁ : O₁.Nonempty) (n₂ : O₂.Nonempty) : (O₁ ∩ O₂).Nonempty := by
  obtain ⟨v₁, hv₁⟩ := n₁
  obtain ⟨v₂, hv₂⟩ := n₂
  have hb₁ := h₁ v₁ hv₁ (v₂ - v₁)
  have hb₂ := (h₂ v₂ hv₂ (v₁ - v₂)).image (fun s => 1 - s)
  obtain ⟨t, ht⟩ := (hb₁.union hb₂).infinite_compl.nonempty
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at ht
  refine ⟨v₁ + t • (v₂ - v₁), ?_, ?_⟩
  · by_contra hc
    exact ht.1 hc
  · have h2 : v₂ + (1 - t) • (v₁ - v₂) ∈ O₂ := by
      by_contra hc
      exact ht.2 ⟨1 - t, hc, by ring⟩
    have e : v₂ + (1 - t) • (v₁ - v₂) = v₁ + t • (v₂ - v₁) := by
      rw [sub_smul, one_smul, smul_sub, smul_sub]
      abel
    rwa [e] at h2

end B0166
