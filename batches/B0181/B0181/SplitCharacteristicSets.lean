module

public import B0181.Configuration.SplitEquations

@[expose] public section

open B0178

namespace B0181.SplitSystem

variable {Λ A M J T : Type} (S : SplitSystem Λ A M J T) (E : List (List (Bool × Λ)))

structure Realizes (l s : Set ℕ) : Prop where
  linear : ∀ (p : ℕ) [Fact p.Prime], p ∈ l →
    S.HasSolution E (fun _ => (1 : AlgebraicClosure (ZMod p) ≃+* AlgebraicClosure (ZMod p)))
  monomial : ∀ p ∈ s, p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
    (n : J → ℕ) (τ : J → L ≃+* L), Function.Injective n ∧ (∀ j, 0 < n j) ∧
      (∀ j z, τ j z = z ^ p ^ n j) ∧ S.HasSolution E τ
  linear_subset : ∀ (L : Type) [Field L] (c : Λ → L),
    S.Solves E (fun _ => 1) c → ringChar L ∈ l
  finite_subset : ∀ (p : ℕ), p.Prime → ∀ (L : Type) [Field L] [Finite L] [CharP L p]
    (τ : J → L ≃+* L) (c : Λ → L), S.Solves E τ c → p ∈ s

variable {S E} {l s : Set ℕ}

theorem Realizes.of_cons [Finite Λ] {u : List (Bool × Λ)} [NeZero u.length]
    (h : S.Realizes (u :: E) l s) :
    (S.withSum u.get).Realizes (E.map (List.map (Prod.map id Sum.inl))) l s := by
  refine ⟨fun p _ hp => (h.linear p hp).cons, fun p hp => ?_, fun L _ c hc =>
    h.linear_subset L _ hc.of_cons,
    fun p hp L _ _ _ τ c hc => h.finite_subset p hp L τ _ hc.of_cons⟩
  obtain ⟨ht, L, _, _, _, n, τ, hi, hn, hτ, hs⟩ := h.monomial p hp
  exact ⟨ht, L, inferInstance, inferInstance, inferInstance, n, τ, hi, hn, hτ, hs.cons⟩

theorem Realizes.of_nil_cons (h : S.Realizes ([] :: E) l s) : S.Realizes E l s := by
  refine ⟨fun p _ hp => ?_, fun p hp => ?_, fun L _ c hc => h.linear_subset L c ?_,
    fun p hp L _ _ _ τ c hc => h.finite_subset p hp L τ c ?_⟩
  · simpa [HasSolution, signedSum] using h.linear p hp
  · simpa [HasSolution, signedSum] using h.monomial p hp
  · simpa [Solves, signedSum] using hc
  · simpa [Solves, signedSum] using hc

variable [Finite Λ] [Finite A] [Finite M] [Finite J] [Finite T] [Nonempty S.Nonunit]

theorem Realizes.rankThree_nil (hS : S.IsAdmissible) (hl : l.Finite) (hlp : l ⊆ primes)
    (hls : l ⊆ s) (h : S.Realizes [] l s) : HasRankThree l s := by
  have hr (x : S.Nonunit) : S.scalar x ≠ S.system.one := fun he => x.2 (Sum.inl_injective he)
  refine GateSystem.exists_rankThree_power hS.factors hr hl hlp hls ?_ ?_ ?_ ?_
  · intro p hp
    have H : Fact p.Prime := ⟨hlp hp⟩
    obtain ⟨v, hv, -⟩ := h.linear p hp
    exact ⟨H, hv.exists_isGateValuation hS⟩
  · intro p hp
    obtain ⟨ht, L, _, _, _, n, τ, hi, hn, hτ, v, hv, -⟩ := h.monomial p hp
    exact ⟨ht, L, inferInstance, inferInstance, inferInstance, _, _, hv.monomial hS hi hn hτ,
      fun _ => rfl⟩
  · intro L _ w c hc hw
    have H := isSolution_of_homogeneous (S := S) hc hw
    simp only [one_zpow] at H
    exact h.linear_subset L _ ⟨H, by simp⟩
  · intro p hp L _ _ _ σ w c hc hw
    exact h.finite_subset p hp L _ _ ⟨isSolution_of_homogeneous (S := S) hc hw, by simp⟩

theorem Realizes.rankThree (hS : S.IsAdmissible) (hl : l.Finite) (hlp : l ⊆ primes)
    (hls : l ⊆ s) (h : S.Realizes E l s) : HasRankThree l s := by
  generalize he : E.length = b
  induction b using Nat.strong_induction_on generalizing Λ A
  rename_i b ih _ _ _
  cases E with
  | nil => exact h.rankThree_nil hS hl hlp hls
  | cons u E =>
    by_cases hn : u = []
    · subst u
      exact ih E.length (by simp at he; omega) hS h.of_nil_cons rfl
    · let : NeZero u.length := ⟨by simpa using hn⟩
      have : Nonempty (S.withSum u.get).Nonunit := by
        obtain ⟨x⟩ := ‹Nonempty S.Nonunit›
        exact ⟨⟨.inl x.1, fun h => x.2 (Sum.inl_injective h)⟩⟩
      exact ih E.length (by simp at he; omega) (hS.withSum u.get) h.of_cons (by simp)

end B0181.SplitSystem
