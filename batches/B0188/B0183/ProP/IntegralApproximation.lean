module

public import B0183.ProP.Denominators

@[expose] public section

open B0176

noncomputable section

namespace B0183

universe u v w

def IntegralFreeRankLimit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) p] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    ∀ (X : Type w) [Countable X], FreeProPBasis p G X →
      ∀ {a b : ℕ} (A : Mat (completedGroupAlgebra G R) a b),
        ∃ d : ℕ, RankLimit (A.map (toLocalization G R)) d ∧
          QuotientRankBound (A.map (toLocalization G R)) d

theorem freeRankLimit_of_integral (h : IntegralFreeRankLimit.{u, v, w}) :
    Statements.FreeRankLimit.{u, v, w} := by
  intro p _ R _ _ _ _ _ _ G _ _ _ _ _ hG X _ hb a b A
  obtain ⟨c, hc, A', hA'⟩ := exists_smul_matrix_eq A
  obtain ⟨d, h1, h2⟩ := h p R G hG X hb A'
  rw [← hA', rankLimit_smul_iff hc] at h1
  rw [← hA', quotientRankBound_smul_iff hc] at h2
  exact ⟨d, h1, h2⟩

end B0183
