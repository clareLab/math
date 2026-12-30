module

public import B0192.LocallyIndicable.CosetOrder
public import B0192.LocallyIndicable.QuotientCharacter

public section

namespace B0192

universe u

variable {P G : Type u} [Group P] [Group G]

theorem isLocallyIndicable_iff_ordered_relators (p : P →* G) (hp : Function.Surjective p)
    (w : P) (hk : p.ker = Subgroup.normalClosure {w}) :
    IsLocallyIndicable G ↔
      ∀ T : Subgroup P, T.FG → ¬ T ≤ p.ker → ∀ A : Finset P,
        (∀ a ∈ A, a * w * a⁻¹ ∈ T) → ∃ S : Finset P,
        ∀ H : Subgroup P, T ≤ H → H.FG → ∀ d : P → ℕ,
          (∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ S, ∀ y ∈ S,
            (d (a * x) = d (b * y) ↔ a * x * (b * y)⁻¹ ∈ H) ∧
            (d (a * x) < d (b * x) ↔ d (a * y) < d (b * y))) →
          ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
            ∀ x : H, ∀ a ∈ A, x.val = a * w * a⁻¹ → χ x = 1 := by
  constructor
  · intro h T _ hn A _
    refine ⟨∅, ?_⟩
    intro H hl hf _ _
    have ht : H.map p ≠ ⊥ := by
      intro he
      apply hn
      intro y hy
      have hh : p y ∈ H.map p := ⟨y, hl hy, rfl⟩
      rw [he, Subgroup.mem_bot] at hh
      exact hh
    let _ : IsMulFG H := hf
    obtain ⟨χ, hs⟩ := h _ ht
      (IsMulFG.of_surjective (p.subgroupMap H) (p.subgroupMap_surjective H))
    refine ⟨χ.comp (p.subgroupMap H), hs.comp (p.subgroupMap_surjective H), ?_⟩
    intro x a _ he
    have hh : p x.val = 1 := by
      rw [← MonoidHom.mem_ker, hk, he]
      exact Subgroup.Normal.conj_mem w (Subgroup.subset_normalClosure (Set.mem_singleton w)) a
    rw [MonoidHom.comp_apply, show p.subgroupMap H x = 1 from Subtype.ext hh, map_one]
  intro h
  apply (isLocallyIndicable_iff_finite_conjugates p hp w hk).mpr
  intro T ht hn A ha
  obtain ⟨S, hs⟩ := h T ht hn A ha
  obtain ⟨Y, hy⟩ := exists_ordered_translates A S
  refine ⟨Y, ?_⟩
  intro H C hl hf he hc _
  obtain ⟨d, hd⟩ := hy C hc
  exact hs H hl hf d (by rw [he]; exact hd)


end B0192
