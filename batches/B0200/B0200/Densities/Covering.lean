module

public import B0198.Statements.Main
public import B0198.Arithmetic.Valuations

public section

namespace B0200

open B0198.Arithmetic B0198.Twists NumberField IsDedekindDomain HeightOneSpectrum

variable {F : Type} [Field F] [NumberField F]

theorem finite_valuation_ne_one (c : F) :
    {p : PrimeIdeal F | c ≠ 0 ∧ p.valuation F c ≠ 1}.Finite := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (finite_valuation_support c hc).subset fun p hp => hp.2

theorem valuation_le_one_of_imp {p : PrimeIdeal F} {c : F} (h : c ≠ 0 → p.valuation F c = 1) :
    p.valuation F c ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h hc).le

theorem exists_covers (E : WeierstrassCurve F) [E.IsElliptic] :
    ∃ S : Finset (PrimeIdeal F), Covers E S := by
  let B := fun c : F => {p : PrimeIdeal F | c ≠ 0 ∧ p.valuation F c ≠ 1}
  have hT : (B 2 ∪ B E.Δ ∪ B E.a₁ ∪ B E.a₂ ∪ B E.a₃ ∪ B E.a₄ ∪ B E.a₆).Finite :=
    ((((((finite_valuation_ne_one 2).union (finite_valuation_ne_one E.Δ)).union
      (finite_valuation_ne_one E.a₁)).union (finite_valuation_ne_one E.a₂)).union
        (finite_valuation_ne_one E.a₃)).union (finite_valuation_ne_one E.a₄)).union
          (finite_valuation_ne_one E.a₆)
  refine ⟨hT.toFinset, fun p hp => ?_, fun p hp => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨two_ne_zero, ?_⟩)))))
    have h := (valuation_eq_one_iff_notMem (K := F) p (r := 2)).not.mpr (not_not.mpr hp)
    rwa [map_ofNat] at h
  · rw [Set.Finite.mem_toFinset] at hp
    simp only [B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hp
    obtain ⟨⟨⟨⟨⟨⟨-, hΔ⟩, h1⟩, h2⟩, h3⟩, h4⟩, h6⟩ := hp
    exact ⟨⟨valuation_le_one_of_imp h1, valuation_le_one_of_imp h2, valuation_le_one_of_imp h3,
      valuation_le_one_of_imp h4, valuation_le_one_of_imp h6⟩, hΔ E.isUnit_Δ.ne_zero⟩

end B0200
