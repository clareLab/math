module

public import B0188.ProP.CosetRank
public import B0188.ProP.ResidualVirtualRank

@[expose] public section

open B0176 B0183

namespace B0188

open IsLocalRing

universe u v

def ResidualFreeByPadicRank : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    TopologicallyGeneratedByFiniteSet G → FreeByPadicIntegers p G →
    ∀ (k : Type u) [Field k] [CharP k p], HasIntegralApproximation G k

def CosetRankInequality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    TopologicallyGeneratedByFiniteSet G → TorsionFreeGroup G →
    ∀ (H : Subgroup G) [CompactSpace H], IsOpen (H : Set G) → FreeByPadicIntegers p H →
    ∀ (e : Fin H.index ≃ G ⧸ H) (k : Type u) [Field k] [CharP k p]
      {a c : ℕ} (A : Mat (completedGroupAlgebra G k) a c) (B),
      IsCosetRestriction H e A B → innerRank A * H.index ≤ innerRank B

theorem residualVirtualRank_iff_cosetRankInequality
    (hr : ResidualFreeByPadicRank.{u, v}) :
    ResidualVirtualRank.{u, v} ↔ CosetRankInequality.{u, v} := by
  constructor
  · intro h p _ G _ _ _ _ _ hG hf ht H _ ho hb e k _ _
    let L : OpenSubgroup G := ⟨H, ho⟩
    have hv : VirtuallyFreeByPadicIntegers p G := ⟨L, hb⟩
    have hh : HasIntegralApproximation H k :=
      hr p H (IsProPGroup.subgroup H hG) (hf.open_subgroup H ho) hb k
    intro a c A B hB
    exact (integralApproximation_iff_cosetRank H ho e hh
      (IsProPGroup.separatingChain_of_finite_generation hG hf).some).mp (h p G hG hf ht hv k) A B hB
  · intro h p _ G _ _ _ _ _ hG hf ht hv k _ _
    obtain ⟨L, hb⟩ := hv
    let H := L.toSubgroup
    have ho : IsOpen (H : Set G) := L.isOpen
    have : CompactSpace H := isCompact_iff_compactSpace.mp L.isClosed.isCompact
    have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
    let e : Fin H.index ≃ G ⧸ H := (Finite.equivFin (G ⧸ H)).symm
    have hh : HasIntegralApproximation H k :=
      hr p H (IsProPGroup.subgroup H hG) (hf.open_subgroup H ho) hb k
    intro a c A
    exact (integralApproximation_iff_cosetRank H ho e hh
      (IsProPGroup.separatingChain_of_finite_generation hG hf).some).mpr
        (fun M N he => h p G hG hf ht H ho hb e k M N he) A

theorem virtualApproximation_of_cosetRankInequality (hr : ResidualFreeByPadicRank.{u, v})
    (hd : CosetRankInequality.{u, v}) : Statements.VirtualApproximation.{u, v} :=
  virtualApproximation_of_residualVirtualRank
    ((residualVirtualRank_iff_cosetRankInequality hr).mpr hd)

theorem rankLimit_freeByPadic_overgroup (hr : ResidualFreeByPadicRank.{u, v})
    {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [CharP (ResidueField R) p]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (H : Subgroup G) [CompactSpace H] (ho : IsOpen (H : Set G))
    (hH : IsProPGroup p H) (hf : TopologicallyGeneratedByFiniteSet H)
    (hb : FreeByPadicIntegers p H) {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, RankLimit A ((d : ℝ) / H.index) := by
  apply rankLimit_denominator H ho
  intro B
  obtain ⟨d, hl, _⟩ := rankLimit_of_residual_approximation hH (natCast_mem_maximalIdeal p)
    (hr p H hH hf hb) (B.map (toLocalization H R))
  exact ⟨d, hl⟩

end B0188
