module

public import B0181.Configuration.LinearEquation
public import B0181.GateCharacteristicSets

@[expose] public section

open B0178

namespace B0181

variable {Λ K A M J T : Type}

def signedSum [AddCommGroup K] (v : Λ → K) (l : List (Bool × Λ)) : K :=
  (l.map (signedValue v)).sum

theorem signedSum_eq [AddCommGroup K] (v : Λ → K) (l : List (Bool × Λ)) :
    signedSum v l = ∑ i : Fin l.length, signedValue v (l.get i) := by
  rw [← Fin.sum_ofFn]
  change _ = (List.ofFn (signedValue v ∘ l.get)).sum
  rw [← List.map_ofFn, List.ofFn_get]
  rfl

theorem signedSum_map {Γ : Type} [AddCommGroup K] (v : Γ → K) (l : List (Bool × Λ))
    (f : Λ → Γ) :
    signedSum v (l.map (Prod.map id f)) = signedSum (v ∘ f) l := by
  rw [signedSum, signedSum, List.map_map]
  rfl

namespace DifferenceGateSystem

variable (S : DifferenceGateSystem Λ A M J T) (E : List (List (Bool × Λ)))

def linearSpectrum : Set ℕ :=
  {p | p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p)
    (τ : J → L ≃+* L) (c : Λ → L), S.IsSolution τ c ∧ ∀ l ∈ E, signedSum c l = 0}

def injectiveLinearSpectrum : Set ℕ :=
  {p | p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
    (n : J → ℕ) (c : Λ → L), S.IsInjectiveSolution p n c ∧ ∀ l ∈ E, signedSum c l = 0}

theorem exists_rankThree_of_linear [Finite Λ] [Finite A] [Finite M] [Finite J] [Finite T]
    [Nonempty S.Nonunit] (hS : S.IsAdmissible) {s : Set ℕ} (h₁ : S.linearSpectrum E ⊆ s)
    (h₂ : s ⊆ S.injectiveLinearSpectrum E) :
    ∃ (n : ℕ) (N : Matroid (Fin n)), N.E = Set.univ ∧ IsSimpleRankThree N ∧
      HasCharacteristicSets N ∅ s s s := by
  generalize he : E.length = b
  induction b using Nat.strong_induction_on generalizing Λ A
  rename_i b ih _ _ _
  cases E with
  | nil =>
    apply exists_rankThree hS
    · rintro p ⟨hp, L, _, _, _, τ, c, hc⟩
      exact h₁ ⟨hp, L, inferInstance, inferInstance, inferInstance, τ, c, hc, by simp⟩
    · intro p hp
      obtain ⟨h, L, _, _, _, n, c, hc, -⟩ := h₂ hp
      exact ⟨h, L, inferInstance, inferInstance, inferInstance, n, c, hc⟩
  | cons l E =>
    by_cases h : l = []
    · subst l
      refine ih E.length (by simp at he; omega) S E hS ?_ ?_ rfl
      · rintro p ⟨hp, L, _, _, _, τ, c, hc, he⟩
        refine h₁ ⟨hp, L, inferInstance, inferInstance, inferInstance, τ, c, hc, ?_⟩
        exact List.forall_mem_cons.mpr ⟨by simp [signedSum], he⟩
      · intro p hp
        obtain ⟨h, L, _, _, _, n, c, hc, he⟩ := h₂ hp
        exact ⟨h, L, inferInstance, inferInstance, inferInstance, n, c, hc,
          (List.forall_mem_cons.mp he).2⟩
    · let : NeZero l.length := ⟨by simpa using h⟩
      let F := S.withSum l.get
      have : Nonempty F.Nonunit := by
        obtain ⟨x⟩ := ‹Nonempty S.Nonunit›
        exact ⟨⟨.inl x.1, fun he => x.2 (Sum.inl_injective he)⟩⟩
      refine ih E.length (by simp at he; omega) F (E.map (List.map (Prod.map id Sum.inl)))
        (hS.withSum l.get) ?_ ?_ (by simp)
      · rintro p ⟨hp, L, _, _, _, τ, c, hc, he⟩
        obtain ⟨hc', ht⟩ := IsSolution.of_withSum (S := S) (t := l.get) hc
        refine h₁ ⟨hp, L, inferInstance, inferInstance, inferInstance, τ, c ∘ Sum.inl,
          hc', List.forall_mem_cons.mpr ⟨by rwa [signedSum_eq], fun u hu => ?_⟩⟩
        rw [← signedSum_map]
        exact he _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
      · intro p hp
        obtain ⟨h, L, _, _, _, n, c, hc, he⟩ := h₂ hp
        obtain ⟨hl, he'⟩ := List.forall_mem_cons.mp he
        rw [signedSum_eq] at hl
        obtain ⟨v, hv, heq⟩ := hc.exists_withSum (t := l.get) hl
        refine ⟨h, L, inferInstance, inferInstance, inferInstance, n, v, hv, ?_⟩
        intro u hu
        obtain ⟨u, hmem, rfl⟩ := List.mem_map.mp hu
        rw [signedSum_map, heq]
        exact he' u hmem

end DifferenceGateSystem

end B0181
