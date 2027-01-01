module

public import B0194.Statements.Main

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u v

namespace Statements

def StrongAtiyahClassT : Prop :=
  ∀ (G : Type u) [Group G], ClassT G → ∀ d : ℕ, IsLcmFiniteSubgroupOrders G d →
    ∀ k : Subfield ℂ,
      (∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), ∃ z : ℤ, (d : ℝ) * tau k A = z) ∧
        rankGroup k G = AddSubgroup.zmultiples (1 / (d : ℝ))

def CenterValuedAtiyahClassT : Prop :=
  ∀ (G : Type u) [Group G], ClassT G → ∀ d : ℕ, IsLcmFiniteSubgroupOrders G d →
    ∀ k : Subfield ℂ, IsConjugationStable k → CenterValuedAtiyah k G

def IndicableTreeAtiyah : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G), (∀ x : T.V, LocallyIndicable (T.stab x)) →
    IsTorsionFree G ∧ IntegralRanks G ∧ CenterValuedAtiyah ⊤ G

def SeparableEdgesAtiyah : Prop :=
  ∀ (G L : Type u) [Group G] [Group L] (T : TreeAction G) (f : G →* L),
    IsTorsionFree L → IntegralRanks L →
    (∀ x : T.V, Function.Injective (f.comp (T.stab x).subtype)) →
    (∀ e : T.Edge, IsSeparableSubgroup ((T.edgeStab e).map f)) →
    IsTorsionFree G ∧ IntegralRanks G

def IteratedClassAtiyah : Prop :=
  ∀ (G : Type u) [Group G], ClassC G → IsTorsionFree G ∧ IntegralRanks G

def QuotientAtiyah : Prop :=
  ∀ (G : Type u) [Group G] (K : Subgroup G) [K.Normal], IsTorsionFree K → IntegralRanks K →
    ClassQ (G ⧸ K) → IsTorsionFree G ∧ IntegralRanks G ∧ ∀ k : Subfield ℂ, RelativelyMaximal k G K

def QuotientClassExamples : Prop :=
  (∀ (G : Type u) [Group G] (K : Subgroup G) [K.Normal], ClassQ K → ClassQ (G ⧸ K) →
    ClassQ G) ∧
  (∀ (G : Type u) [Group G] (n : ℕ) (T : Fin n → TreeAction G),
    (∀ x : (i : Fin n) → (T i).V, LocallyIndicable ↥(⨅ i, (T i).stab (x i))) → ClassQ G) ∧
  (∀ (n n' : ℕ) (k : Fin n → Type u) (k' : Fin n' → Type u) [∀ i, Field (k i)]
    [∀ j, Field (k' j)], (∀ i, ringChar (k i) ≠ 0) → (∀ j, ringChar (k' j) ≠ 0) →
    ∀ H : Subgroup (((i : Fin n) → Matrix.GeneralLinearGroup (Fin 2) (k i)) ×
      ((j : Fin n') → ProjectiveGeneralLinearGroupTwo (k' j))),
      IsTorsionFree H → ClassQ H) ∧
  (ClassT HigmanGroup ∧ IsTorsionFree HigmanGroup ∧ IntegralRanks HigmanGroup)

def GraphClassApproximation : Prop :=
  ∀ (G : Type u) [Group G], ClassLPlus G →
    (∀ k : Subfield ℂ, IsMaximalRank (tauFun k G)) ∧
    ∀ (r : ℕ) (q : FreeGroup (Fin r) →* G), MarkedApproximation q

def CoamenableRanks : Prop :=
  (∀ (G : Type u) [Group G] (H : Subgroup G) (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n)
    (S : Finset G), 1 ∈ S → (∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S) →
    ∀ P : Finset (G ⧸ H), P.Nonempty →
      ∀ (c : G ⧸ H → G) (hc : ∀ x, ((c x : G) : G ⧸ H) = x),
        0 ≤ vnRank (compress c hc A S P) / P.card - vnRank A ∧
        vnRank (compress c hc A S P) / P.card - vnRank A ≤
          m * (cosetBoundary H S P).card / P.card) ∧
  ∀ (G : Type u) [Group G] (H : Subgroup G), IsCoamenable H → ∀ k : Subfield ℂ,
    RelativelyMaximal k G H ∧ (IsMaximalRank (tauFun k H) → IsMaximalRank (tauFun k G))

def RelativeMaximality : Prop :=
  ∀ (G : Type u) [Group G] (K : Subgroup G) [K.Normal], ClassB (G ⧸ K) →
    ∀ k : Subfield ℂ, RelativelyMaximal k G K

def VertexTwist : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G) (d : ℕ)
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
    (∀ x : T.V, IsUnitarizableOn π (T.stab x)) → Twists π ∧ BettiTwists π

def TransferTwist : Prop :=
  ∀ (G : Type u) [Group G] (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
    ((∃ H : Subgroup G, IsCoamenable H ∧ Twists (π.comp H.subtype)) ∨
      (∃ (K : Subgroup G) (_ : K.Normal), Twists (π.comp K.subtype) ∧
        (ClassB (G ⧸ K) ∨ (IsTorsionFree K ∧ IntegralRanks K ∧ ClassQ (G ⧸ K)))) ∨
      IsAmenable π.range ∨ ClassB π.range ∨ ClassLPlus G) →
    Twists π ∧ BettiTwists π

def LcmRankLowerBound : Prop :=
  ∀ (G : Type u) [Group G] (d : ℕ), IsLcmFiniteSubgroupOrders G d →
    ∀ k : Subfield ℂ, (1 / (d : ℝ)) ∈ rankGroup k G

def MatrixModels : Prop :=
  ∀ (k G D : Type u) [Field k] [Group G] [DivisionRing D] (φ : MonoidAlgebra k G →+* D),
    LocallyIndicable G → IsHughesFree k G D φ →
    (∀ (I : Type u) (ω : Ultrafilter I) (n : I → ℕ)
      (σ : ∀ i, G → Matrix (Fin (n i)) (Fin (n i)) k), IsMatrixModel ω n σ →
      (∀ i g, IsUnit (σ i g)) → ∀ (m n' : ℕ) (A : Mat (MonoidAlgebra k G) m n'),
        Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / n i) ω
          (𝓝 (rowRank (A.map φ) : ℝ))) ∧
    ((∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ rowRank (A.map φ)) ↔
      DominatesModelLimits k G fun _ _ A => (rowRank (A.map φ) : ℝ))

def AugmentationQuotients : Prop :=
  ∀ (G : Type u) [Group G] (k : Subfield ℂ),
    (∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A) →
    LocallyIndicable G ∧
    (∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), (augRank A : ℝ) ≤ vnRank A) ∧
    DominatesModelLimits k G (tauFun k G) ∧
    ∀ (N : Subgroup G) [N.Normal], (IsSofic (G ⧸ N) ∨ HasUnitaryRankApproximations (G ⧸ N)) →
      ∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n),
        tau k (A.map (MonoidAlgebra.mapDomain (QuotientGroup.mk' N))) ≤ tau k A

def FiniteGroupRanks : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n),
    vnRank A = regularRank A

def AmenableImageTwist : Prop :=
  (∀ (G : Type u) [Group G] (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
    IsAmenable π.range → Twists π ∧ BettiTwists π) ∧
  ∀ (G : Type u) [Group G] (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (H : Subgroup G), IsCoamenable H → Twists (π.comp H.subtype) → Twists π ∧ BettiTwists π

def UnitarizableTwist : Prop :=
  ∀ (G : Type u) [Group G] (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (H : Subgroup G), IsCoamenable H → IsUnitarizableOn π H → Twists π ∧ BettiTwists π

end Statements

end B0194

namespace B0194.Statements

universe u

def FiniteStabilizerRanks : Prop :=
  ∀ (G : Type u) [Group G], (∀ S : Finset G, ∃ H : Subgroup G, (∀ g ∈ S, g ∈ H) ∧
    ∃ T : TreeAction H, ∀ v, Finite (T.stab v)) → ∀ k : Subfield ℂ,
    rankGroup k G = AddSubgroup.closure
      {x | ∃ H : Subgroup G, Finite H ∧ 1 / (Nat.card H : ℝ) = x} ∧
    ∀ d : ℕ, IsLcmFiniteSubgroupOrders G d →
      (∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), ∃ z : ℤ, (d : ℝ) * tau k A = z) ∧
        rankGroup k G = AddSubgroup.zmultiples (1 / (d : ℝ))

end B0194.Statements

namespace B0194.Statements

open Filter Topology

universe u v w z

def MarkedRankConvergence : Prop :=
  ∀ (F : Type u) (G : Type v) [Group F] [Group G] (I : Type w) (Q : I → Type z)
    [∀ i, Group (Q i)] (q : F →* G) (p : ∀ i, F →* Q i) (l : Filter I),
    (∀ g, ∀ᶠ i in l, p i g = 1 ↔ q g = 1) →
    ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ F) m n),
      let r := vnRank (A.map (MonoidAlgebra.mapDomain q))
      let s := fun i => vnRank (A.map (MonoidAlgebra.mapDomain (p i)))
      (∀ a : ℝ, a < r → ∀ᶠ i in l, a < s i) ∧
        (IsAmenable q.range ∨
          IsMaximalRank (fun m n (B : Mat (MonoidAlgebra ℂ q.range) m n) => vnRank B) →
          Tendsto s l (𝓝 r))

end B0194.Statements

namespace B0194.Statements

universe u

def FiniteEdgeRanks : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G), (∀ e : T.Edge, Finite (T.edgeStab e)) →
    ∀ d : ℕ, 0 < d →
      ((∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z) ↔
        ∀ (v : T.V) (m n : ℕ) (A : Mat (MonoidAlgebra ℂ (T.stab v)) m n),
          ∃ z : ℤ, (d : ℝ) * vnRank A = z)

end B0194.Statements

namespace B0194

universe u v w

namespace Statements

def SimultaneousSelection : Prop :=
  ∀ (G : Type u) [Group G] (d : ℕ), 0 < d →
    (∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z) →
    ∀ (I : Type w) [Fintype I] (J : I → Type v) [∀ i, Fintype (J i)]
      (W : ∀ i, Submodule ℂ (L2 (J i × G))), (∀ i, TreeAction.IsInvariantSpace (W i)) →
      ∀ c : I → ℝ, ∃ X : ∀ i, Submodule ℂ (L2 (J i × G)),
        (∀ i, TreeAction.IsInvariantSpace (X i) ∧ IsProjectedSolution (X i) ∧
          (∃ z : ℤ, (d : ℝ) * TreeAction.traceDimension (X i) = z) ∧
          (IsProjectedSolution (W i) → X i = W i)) ∧
        (∀ i j (M : Matrix (J j) (J i) (MonoidAlgebra ℂ G)),
          MapsByConvolution M (W i) (W j) → MapsByConvolution M (X i) (X j)) ∧
        ∑ i, c i * TreeAction.traceDimension (X i) ≤
          ∑ i, c i * TreeAction.traceDimension (W i)

end Statements

end B0194

namespace B0194.Statements

universe u

def SeparableEdgeRanks : Prop :=
  ∀ (G L : Type u) [Group G] [Group L] (T : TreeAction G) (f : G →* L),
    (∀ x : T.V, Function.Injective (f.comp (T.stab x).subtype)) →
    (∀ e : T.Edge, IsSeparableSubgroup ((T.edgeStab e).map f)) →
    ∀ d : ℕ, 0 < d →
      (∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ L) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z) →
      ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z

def EdgeOrbitRanks : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ x y : T.V, T.graph.Adj x y → Infinite ↥(T.stab x ⊓ T.stab y) →
      (Set.range fun g : T.stab x => (g : G) • y).Finite) →
    ∀ d : ℕ, 0 < d →
      ((∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z) ↔
        ∀ (v : T.V) (m n : ℕ) (A : Mat (MonoidAlgebra ℂ (T.stab v)) m n),
          ∃ z : ℤ, (d : ℝ) * vnRank A = z)

def CoamenableEdgeRanks : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ x y, T.graph.Adj x y →
      let H := (T.stab y).subgroupOf (T.stab x)
      Finite H ∨ H.FiniteIndex ∨ (H.Normal ∧ IsCoamenable H)) →
    ∀ d : ℕ, 0 < d →
      ((∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z) ↔
        ∀ (v : T.V) (m n : ℕ) (A : Mat (MonoidAlgebra ℂ (T.stab v)) m n),
          ∃ z : ℤ, (d : ℝ) * vnRank A = z)

def VertexRankGroups : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v, (∃ L : Subgroup (T.stab v), L.FiniteIndex ∧ IsAmenable L ∧ LocallyIndicable L) ∨
      ((∃ d : ℕ, 0 < d ∧ ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ (T.stab v)) m n),
        ∃ z : ℤ, (d : ℝ) * vnRank A = z) ∧
        ∀ w, T.graph.Adj v w →
          let H := (T.stab w).subgroupOf (T.stab v)
          Finite H ∨ H.FiniteIndex ∨ (H.Normal ∧ IsCoamenable H))) →
      rankGroup ⊤ G = (⨆ v, rankGroup ⊤ (T.stab v)) ∧
      ((∀ v, ∃ d : ℕ, IsLcmFiniteSubgroupOrders (T.stab v) d ∧
        ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ (T.stab v)) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z) →
        ∀ k : Subfield ℂ, rankGroup k G = AddSubgroup.closure
          {x | ∃ H : Subgroup G, Finite H ∧ 1 / (Nat.card H : ℝ) = x})

def AmenableIndicableTree : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v, IsAmenable (T.stab v) ∧ LocallyIndicable (T.stab v)) →
    IsTorsionFree G ∧ IntegralRanks G ∧ ∀ k : Subfield ℂ, CenterValuedAtiyah k G

end B0194.Statements

namespace B0194

universe u

namespace Statements

def LocalCenterValuedAtiyah : Prop :=
  ∀ (G : Type u) [Group G] (k : Subfield ℂ),
    ((∀ S : Finset G, ∃ H : Subgroup G, (∀ g ∈ S, g ∈ H) ∧ CenterValuedAtiyah k H) →
      CenterValuedAtiyah k G) ∧
    (IsConjugationStable k →
      (∀ S : Finset G, ∃ H : Subgroup G, (∀ g ∈ S, g ∈ H) ∧ Finite H) →
        CenterValuedAtiyah k G)

def CenterValuedAndScalarRanks : Prop :=
  ∀ (G : Type u) [Group G] (k : Subfield ℂ),
    let R := AddSubgroup.closure {x : ℝ | ∃ H : Subgroup G, Finite H ∧ 1 / (Nat.card H : ℝ) = x}
    (CenterValuedAtiyah k G → rankGroup k G = R) ∧
      ((∀ g : G, g ≠ 1 → (Set.range fun h : G => h * g * h⁻¹).Infinite) →
        rankGroup k G = R → CenterValuedAtiyah k G)

def FiniteEdgeCenterRanks : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G), (∀ e : T.Edge, Finite (T.edgeStab e)) →
    (∀ L : AddSubgroup (L2 G),
      (∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), centerValuedRank A ∈ L) ↔
      ∀ (v : T.V) (m n : ℕ) (A : Mat (MonoidAlgebra ℂ (T.stab v)) m n),
        centerValuedRank (A.map (MonoidAlgebra.mapDomain (T.stab v).subtype)) ∈ L) ∧
    rankGroup ⊤ G = (⨆ v, rankGroup ⊤ (T.stab v)) ∧
    ((∀ v, CenterValuedAtiyah ⊤ (T.stab v)) → CenterValuedAtiyah ⊤ G)

end Statements

end B0194

namespace B0194.Statements

universe u

def IteratedTreeCenterRanks : Prop :=
  ∀ (G : Type u) [Group G],
    (∀ P : GroupClass.{u}, IsoClosed P →
      (∀ (H : Type u) [Group H], Finite H → P H) →
      (∀ (H : Type u) [Group H], IsAmenable H → LocallyIndicable H → P H) →
      UnionClosed P →
      (∀ (H : Type u) [Group H] (T : TreeAction H), (∀ v, P (T.stab v)) →
        ((∀ e : T.Edge, Finite (T.edgeStab e)) ∨
          ∀ v, (∃ K : Subgroup (T.stab v), K.FiniteIndex ∧ IsAmenable K ∧ LocallyIndicable K) ∨
            ((∃ d, IsLcmFiniteSubgroupOrders (T.stab v) d) ∧
              ∀ w, T.graph.Adj v w →
                let J := (T.stab w).subgroupOf (T.stab v)
                Finite J ∨ J.FiniteIndex ∨ (J.Normal ∧ IsCoamenable J))) → P H) → P G) →
    CenterValuedAtiyah ⊤ G ∧ ∀ k : Subfield ℂ,
      rankGroup k G = AddSubgroup.closure
        {x | ∃ H : Subgroup G, Finite H ∧ 1 / (Nat.card H : ℝ) = x} ∧
      (∀ d, IsLcmFiniteSubgroupOrders G d →
        (∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), ∃ z : ℤ, (d : ℝ) * tau k A = z) ∧
          rankGroup k G = AddSubgroup.zmultiples (1 / (d : ℝ))) ∧
      (((∀ g : G, g ≠ 1 → (Set.range fun h : G => h * g * h⁻¹).Infinite) ∨
        (∀ H : Subgroup G, Finite H → ∀ g : H, g⁻¹ = g)) → CenterValuedAtiyah k G)

end B0194.Statements

namespace B0194.Statements

open Filter Topology

universe u

def FiniteWindowBounds : Prop :=
  ∀ (G E : Type u) [Group G] [DivisionRing E] (m n : ℕ)
    (A : Mat (MonoidAlgebra E G) m n) (S U : Finset G), S ⊆ U →
    (∀ i j g, g ∈ (A i j).coeff.support → ∀ x ∈ S, g⁻¹ * x ∈ U) →
    let w := rowRank (fun (p : Fin m × S) (q : Fin n × U) =>
      (A p.1 q.1).coeff (p.2.val * q.2.val⁻¹))
    (∀ (Q : Type u) [Group Q] [Fintype Q] (q : G →* Q), Set.InjOn q U →
      let r := regularRank (A.map (MonoidAlgebra.mapDomain q))
      (S.card : ℝ) * r ≤ w ∧ (w : ℝ) ≤ U.card * r) ∧
    ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), Function.Injective φ →
      S.card * rowRank (A.map φ) ≤ w ∧ w ≤ U.card * rowRank (A.map φ)

def OreHughesFree : Prop :=
  ∀ (G E : Type u) [Group G] [DivisionRing E] [NoZeroDivisors (MonoidAlgebra E G)],
    (∀ a b : MonoidAlgebra E G, b ≠ 0 → ∃ s r : MonoidAlgebra E G, s ≠ 0 ∧ s * a = r * b) →
    UniqueHughesFree E G ∧
    ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), Function.Injective φ →
      Subfield.closure (Set.range φ) = ⊤ → IsHughesFree E G D φ

def AmenableDivisionRanks : Prop :=
  ∀ (G E : Type u) [Group G] [DivisionRing E] [NoZeroDivisors (MonoidAlgebra E G)],
    IsAmenable G → UniqueHughesFree E G ∧
    ∀ (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n) (D : Type u) [DivisionRing D]
      (φ : MonoidAlgebra E G →+* D), Function.Injective φ →
      (∀ (L : Type u) [DivisionRing L] (ψ : MonoidAlgebra E G →+* L), Function.Injective ψ →
        rowRank (A.map φ) = rowRank (A.map ψ)) ∧
      ∀ (I : Type u) (l : Filter I) (P : FiniteQuotientFamily G I),
        (∀ g, g ≠ 1 → ∀ᶠ i in l, P.π i g ≠ 1) →
        Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l
          (𝓝 (rowRank (A.map φ) : ℝ))

end B0194.Statements

namespace B0194.Statements

open Filter

universe u

def AbelianQuotientLimit : Prop :=
  ∀ (H I : Type u) [Group H] [Group.FG H] (B : I → Type u)
    [∀ i, CommGroup (B i)] [∀ i, Finite (B i)] (p : ∀ i, H →* B i),
    (∀ i, Function.Surjective (p i)) → ∀ ω : Ultrafilter I,
    Tendsto (fun i => Nat.card (B i)) ω atTop →
    ∃ (L : Type u) (_ : CommGroup L) (_ : Group.FG L) (_ : Infinite L)
      (q : H →* L) (χ : L →* Multiplicative ℤ), Function.Surjective q ∧
      Function.Surjective χ ∧ ∀ S : Finset H,
        ∀ᶠ i in (ω : Filter I), ∀ x ∈ S, ∀ y ∈ S, p i x = p i y ↔ q x = q y

def CyclicTwistApproximation : Prop :=
  ∀ (G I : Type u) [Group G] (P : FiniteQuotientFamily G I) (ω : Ultrafilter I)
    (H : Subgroup G), H ≠ ⊥ → H.FG →
    Tendsto (fun i => Nat.card (Group.Abelianization (H.map (P.π i)))) ω atTop →
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
      ∀ (E : Type u) [DivisionRing E] (m n : ℕ) (A : Mat (MonoidAlgebra E H) m n)
        (δ : ℝ), 0 < δ → ∀ᶠ i in (ω : Filter I),
        ∀ (C : Type u) [Group C] [Fintype C] (t : Multiplicative ℤ →* C),
          let q := (P.π i).comp H.subtype
          |regularRank (A.map (MonoidAlgebra.mapDomain (q.prod (t.comp χ)))) -
            regularRank (A.map (MonoidAlgebra.mapDomain q))| ≤ δ * n

end B0194.Statements

namespace B0194.Statements

open Filter Topology

universe u

def CyclicRankLimit : Prop :=
  ∀ (G I : Type u) [Group G] (P : FiniteQuotientFamily G I) (ω : Ultrafilter I),
    P.Growing ω → ∀ (E : Type u) [DivisionRing E],
    ∃ r : SylvesterRank (MonoidAlgebra E G),
      (∀ m n (A : Mat (MonoidAlgebra E G) m n),
        Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) ω
          (𝓝 (r.rank A))) ∧
      ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
        ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
          ∀ m n (A : Mat (MonoidAlgebra E H) m n)
            (C : I → Type u) [∀ i, Group (C i)] [∀ i, Fintype (C i)]
            (t : ∀ i, Multiplicative ℤ →* C i),
            Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain
              (((P.π i).comp H.subtype).prod ((t i).comp χ))))) ω
              (𝓝 (r.rank (A.map (MonoidAlgebra.mapDomain H.subtype))))

def CofinalAbelianImages : Prop :=
  ∀ (G I : Type u) [Group G], LocallyIndicable G →
    (∀ K : Subgroup G, K.FG → IsSeparableSubgroup K) →
    ∀ (P : FiniteQuotientFamily G I) (l : Filter I),
      (∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∀ᶠ i in l, (P.π i).ker ≤ N) →
      P.Growing l

def UniformCoefficientBound : Prop :=
  ∀ (G I : Type u) [Group G] (P : FiniteQuotientFamily G I) (l : Filter I), P.Growing l →
    ∀ T : Finset G, T.Nonempty → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ g ∈ T,
      ∀ (E : Type u) [DivisionRing E] (m n : ℕ) (A : G → Mat E m n),
        let M : Mat (MonoidAlgebra E G) m n :=
          fun j k => ∑ t ∈ T, MonoidAlgebra.single t (A t j k)
        (rowRank (A g) : ℝ) ≤
          (1 + δ) * regularRank (M.map (MonoidAlgebra.mapDomain (P.π i)))

def ScalarApproximation : Prop :=
  ∀ (G I : Type u) [Group G] (P : FiniteQuotientFamily G I) (l : Filter I), P.Growing l →
    ∀ (E : Type u) [DivisionRing E] (x : MonoidAlgebra E G), x ≠ 0 →
      Tendsto (fun i => regularRank
        (Matrix.of fun (_ _ : Fin 1) => MonoidAlgebra.mapDomain (P.π i) x)) l (𝓝 1)

def RegularRealization : Prop :=
  ∀ (G I : Type u) [Group G] (P : FiniteQuotientFamily G I) (ω : Ultrafilter I), P.Growing ω →
    ∀ (E : Type u) [DivisionRing E], ∃ (R : Type u) (_ : Ring R)
      (φ : MonoidAlgebra E G →+* R) (s : SylvesterRank R), Function.Injective φ ∧
      (∀ x, x ≠ 0 → IsUnit (φ x)) ∧
      (∀ m n (A : Mat R m n), s.rank A = 0 ↔ A = 0) ∧
      (∀ m n (A : Mat R m n), ∃ B : Mat R n m, A * B * A = A) ∧
      (∀ n (A : Mat R n n), IsUnit A ↔ s.rank A = n) ∧
      ∀ m n (A : Mat (MonoidAlgebra E G) m n),
        Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) ω
          (𝓝 (s.rank (A.map φ)))

def OreApproximation : Prop :=
  ∀ (G I : Type u) [Group G] (P : FiniteQuotientFamily G I) (l : Filter I) [l.NeBot],
    P.Growing l → ∀ (E : Type u) [DivisionRing E],
      (∀ a b : MonoidAlgebra E G, b ≠ 0 → ∃ s r : MonoidAlgebra E G, s ≠ 0 ∧ s * a = r * b) →
      LocallyIndicable G ∧ UniqueHughesFree E G ∧
      ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), Function.Injective φ →
        ∀ m n (A : Mat (MonoidAlgebra E G) m n),
          Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l
            (𝓝 (rowRank (A.map φ) : ℝ))

def TwistedModelRank : Prop :=
  ∀ (k G D : Type u) [Field k] [Group G] [DivisionRing D] (φ : MonoidAlgebra k G →+* D)
    (I : Type u) (ω : Ultrafilter I) (s : I → ℕ) (σ : ∀ i, G → Mat k (s i) (s i)),
    IsMatrixModel ω s σ → ∃ r : SylvesterRank (MonoidAlgebra k G),
      ∀ m n (A : Mat (MonoidAlgebra k G) m n),
        Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / s i) ω (𝓝 (r.rank A))

def OreMatrixModels : Prop :=
  ∀ (k G D : Type u) [Field k] [Group G] [DivisionRing D] (φ : MonoidAlgebra k G →+* D),
    LocallyIndicable G → Function.Injective φ →
    (∀ a b : MonoidAlgebra k G, b ≠ 0 → ∃ s r : MonoidAlgebra k G, s ≠ 0 ∧ s * a = r * b) →
    (∀ (I : Type u) (ω : Ultrafilter I) (s : I → ℕ) (σ : ∀ i, G → Mat k (s i) (s i)),
      IsMatrixModel ω s σ → ∀ m n (A : Mat (MonoidAlgebra k G) m n),
        Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / s i) ω
          (𝓝 (rowRank (A.map φ) : ℝ))) ∧
    ((∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ rowRank (A.map φ)) ↔
      DominatesModelLimits k G (fun _ _ A => (rowRank (A.map φ) : ℝ)))

end B0194.Statements

namespace B0194.Statements

open MonoidAlgebra

universe u

def OreScalarCriterion : Prop :=
  ∀ (R : Type u) [Ring R] [Nontrivial R] [NoZeroDivisors R],
    (∀ a b : R, b ≠ 0 → ∃ s r : R, s ≠ 0 ∧ s * a = r * b) →
    ∀ s : SylvesterRank R, (∀ a : R, a ≠ 0 → s.rank (Matrix.of fun (_ _ : Fin 1) => a) = 1) →
      ∀ (D : Type u) [DivisionRing D] (φ : R →+* D), Function.Injective φ →
        ∀ m n (A : Mat R m n), s.rank A = rowRank (A.map φ)

def AmenableModelDomination : Prop :=
  ∀ (G : Type u) [Group G] (k : Subfield ℂ), IsAmenable G →
    (∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A) →
    (∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra k G →+* D), Function.Injective φ →
      ∀ m n (A : Mat (MonoidAlgebra k G) m n), tau k A = rowRank (A.map φ)) ∧
    DominatesModelLimits k G (tauFun k G)

def CoamenableQuotientBound : Prop :=
  ∀ (G : Type u) [Group G] (k : Subfield ℂ) (N : Subgroup G) [N.Normal], IsCoamenable N →
    (∀ m n (A : Mat (MonoidAlgebra k N) m n), (augRank A : ℝ) ≤ tau k A) →
    ∀ m n (A : Mat (MonoidAlgebra k G) m n),
      tau k (A.map (mapDomain (QuotientGroup.mk' N))) ≤ tau k A

end B0194.Statements

namespace B0194.Statements

open Filter Topology MonoidAlgebra

open scoped Classical

universe u v w z

def UnitaryRankConvergence : Prop :=
  ∀ (G : Type u) (Q : Type v) [Group G] [Group Q] (q : G →* Q) (I : Type w)
    (l : Filter I) (d : I → ℕ) (σ : ∀ i, G → Mat ℂ (d i) (d i)), (∀ i, 0 < d i) →
    (∀ i, σ i 1 = 1) → (∀ i g, σ i g ∈ Matrix.unitaryGroup (Fin (d i)) ℂ) →
    (∀ g h, Tendsto (fun i => ((σ i (g * h) - σ i g * σ i h).rank : ℝ) / d i) l (𝓝 0)) →
    (∀ g, Tendsto (fun i => (σ i g).trace / (d i : ℂ)) l
      (𝓝 (if q g = 1 then 1 else 0))) →
    ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n),
      (∀ a, a < vnRank (A.map (mapDomain q)) →
        ∀ᶠ i in l, a < ((modelMatrix (σ i) A).rank : ℝ) / d i) ∧
      ((∀ g, q g = 1 → Tendsto (fun i => ((σ i g - 1).rank : ℝ) / d i) l (𝓝 0)) →
        (IsAmenable q.range ∨ IsMaximalRank (tauFun ⊤ q.range)) →
        Tendsto (fun i => ((modelMatrix (σ i) A).rank : ℝ) / d i) l
          (𝓝 (vnRank (A.map (mapDomain q)))))

def ModelQuotientBounds : Prop :=
  ∀ (G : Type u) (Q : Type v) [Group G] [Group Q] (q : G →* Q), Function.Surjective q →
    (IsSofic Q → HasUnitaryRankApproximations Q ∧
      ∀ k : Subfield ℂ, DominatesModelLimits k G (tauFun k G) →
        ∀ m n (A : Mat (MonoidAlgebra k G) m n), tau k (A.map (mapDomain q)) ≤ tau k A) ∧
    (HasUnitaryRankApproximations Q → DominatesModelLimits ℂ G (fun _ _ A => vnRank A) →
      ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank (A.map (mapDomain q)) ≤ vnRank A)

def InvertibleModelApproximation : Prop :=
  ∀ (k : Type v) [Field k],
    (∀ n (A B : Mat k n n), ∃ U : Mat k n n, IsUnit U ∧ (U - A).rank ≤ (1 - B * A).rank) ∧
    ∀ (G : Type u) [Group G] (I : Type w) (ω : Ultrafilter I) (d : I → ℕ)
      (σ : ∀ i, G → Mat k (d i) (d i)), IsMatrixModel ω d σ →
        ∃ ρ : ∀ i, G → Mat k (d i) (d i), IsMatrixModel ω d ρ ∧ (∀ i g, IsUnit (ρ i g)) ∧
          ∀ g, Tendsto (fun i => ((ρ i g - σ i g).rank : ℝ) / d i) ω (𝓝 0)

def InvertibleModelCriterion : Prop :=
  ∀ (G : Type u) (k : Type v) (D : Type w) [Group G] [Field k] [DivisionRing D]
    (φ : MonoidAlgebra k G →+* D),
    (∀ (I : Type u) (ω : Ultrafilter I) (d : I → ℕ) (ρ : ∀ i, G → Mat k (d i) (d i)),
      IsMatrixModel ω d ρ → (∀ i g, IsUnit (ρ i g)) →
      ∀ m n (A : Mat (MonoidAlgebra k G) m n),
        Tendsto (fun i => (rowRank (twistedModel φ (ρ i) A) : ℝ) / d i) ω
          (𝓝 (rowRank (A.map φ) : ℝ))) →
    (∀ (I : Type u) (ω : Ultrafilter I) (d : I → ℕ) (σ : ∀ i, G → Mat k (d i) (d i)),
      IsMatrixModel ω d σ → ∀ m n (A : Mat (MonoidAlgebra k G) m n),
        Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / d i) ω
          (𝓝 (rowRank (A.map φ) : ℝ))) ∧
    ((∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ rowRank (A.map φ)) ↔
      DominatesModelLimits k G (fun _ _ A => rowRank (A.map φ)))

end B0194.Statements

namespace B0194.Statements

open MonoidAlgebra

open scoped Classical

universe u v w z

def HughesFreeCyclicTwist : Prop :=
  ∀ (G : Type u) (E : Type v) (D : Type w) [Group G] [DivisionRing E] [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
    ∀ (H : Subgroup G), H.FG → ∀ χ : H →* Multiplicative ℤ, Function.Surjective χ →
    ∀ (C : Type z) [Group C] [Fintype C] (t : Multiplicative ℤ →* C)
      (T : Finset H) (m n : ℕ) (A : H → Mat E m n),
      rowRank (Matrix.of fun (p : Fin m × C) (q : Fin n × C) =>
        ∑ g ∈ T, if t (χ g) * q.2 = p.2 then φ (single g.val (A g p.1 q.1)) else 0) =
      Fintype.card C * rowRank (Matrix.of fun (i : Fin m) (j : Fin n) =>
        ∑ g ∈ T, φ (single g.val (A g i j)))

def HughesFreeCoefficientBound : Prop :=
  ∀ (G : Type u) [Group G], LocallyIndicable G → ∀ T : Finset G, T.Nonempty → ∃ g ∈ T,
    ∀ (E : Type v) (D : Type w) [DivisionRing E] [DivisionRing D]
      (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
      ∀ m n (A : G → Mat E m n), rowRank (A g) ≤
        rowRank (Matrix.of fun (i : Fin m) (j : Fin n) => ∑ t ∈ T, φ (single t (A t i j)))

def HughesFreeInvertibleSum : Prop :=
  ∀ (G : Type u) (E : Type v) (D : Type w) [Group G] [DivisionRing E] [DivisionRing D],
    LocallyIndicable G → ∀ φ : MonoidAlgebra E G →+* D, IsHughesFree E G D φ →
    ∀ T : Finset G, T.Nonempty → ∀ n (A : G → Mat E n n), (∀ g ∈ T, IsUnit (A g)) →
      IsUnit (Matrix.of fun (i j : Fin n) => ∑ g ∈ T, φ (single g (A g i j)))

end B0194.Statements

namespace B0194.Statements

open MonoidAlgebra Filter Topology

universe u v w z

def FiniteImageFactorization : Prop :=
  ∀ (G : Type u) (E : Type v) [Group G] [DivisionRing E] (T : Finset G), T.Nonempty →
    ∀ m n r (A : G → Mat E m n), (∀ g ∈ T, r ≤ rowRank (A g)) →
      let M : Mat (MonoidAlgebra E G) m n := fun i j => ∑ g ∈ T, single g (A g i j)
      (∃ (X : Mat (MonoidAlgebra E G) m r) (Y : Mat (MonoidAlgebra E G) r n), M = X * Y) →
      (∀ (I : Type u) (P : FiniteQuotientFamily G I) (l : Filter I), P.Growing l →
        Tendsto (fun i => regularRank (M.map (mapDomain (P.π i)))) l (𝓝 (r : ℝ))) ∧
      (LocallyIndicable G → ∀ (D : Type w) [DivisionRing D] (φ : MonoidAlgebra E G →+* D),
        IsHughesFree E G D φ → rowRank (M.map φ) = r)

def ModelFactorization : Prop :=
  ∀ (G : Type u) (k : Type v) (D : Type w) [Group G] [Field k] [DivisionRing D],
    LocallyIndicable G → ∀ φ : MonoidAlgebra k G →+* D, IsHughesFree k G D φ →
    ∀ T : Finset G, T.Nonempty → ∀ m n r (A : G → Mat k m n), (∀ g ∈ T, r ≤ rowRank (A g)) →
      let M : Mat (MonoidAlgebra k G) m n := fun i j => ∑ g ∈ T, single g (A g i j)
      (∃ (X : Mat (MonoidAlgebra k G) m r) (Y : Mat (MonoidAlgebra k G) r n), M = X * Y) →
      ∀ (I : Type z) (ω : Ultrafilter I) (d : I → ℕ) (σ : ∀ i, G → Mat k (d i) (d i)),
        IsMatrixModel ω d σ →
        Tendsto (fun i => (rowRank (twistedModel φ (σ i) M) : ℝ) / d i) ω (𝓝 (r : ℝ))

def TwistedScalarApproximation : Prop :=
  ∀ (G : Type u) (k : Type v) (D : Type w) [Group G] [Field k] [DivisionRing D],
    LocallyIndicable G → ∀ φ : MonoidAlgebra k G →+* D, IsHughesFree k G D φ →
    ∀ (I : Type z) (ω : Ultrafilter I) (d : I → ℕ) (σ : ∀ i, G → Mat k (d i) (d i)),
      IsMatrixModel ω d σ → ∀ x : MonoidAlgebra k G, x ≠ 0 →
        Tendsto (fun i => (rowRank (twistedModel φ (σ i)
          (Matrix.of fun (_ _ : Fin 1) => x)) : ℝ) / d i) ω (𝓝 1)

end B0194.Statements

namespace B0194

open Filter Topology MonoidAlgebra

open scoped Classical

universe u v w z

variable {G : Type u} [Group G] {E : Type v} [DivisionRing E] {H : Subgroup G}
  {m n : ℕ}

namespace Statements

def CyclicModelRank : Prop :=
  ∀ (G : Type u) (k : Type v) (D : Type w) [Group G] [Field k] [DivisionRing D]
    (φ : MonoidAlgebra k G →+* D), IsHughesFree k G D φ →
    ∀ (H : Subgroup G), H.FG → ∀ χ : H →* Multiplicative ℤ, Function.Surjective χ →
    ∀ (N : ℕ) (σ : G → Mat k N N) (C : Type z) [Group C] [Fintype C]
      (b : Multiplicative ℤ →* C) (T : Finset H) (m n : ℕ) (A : H → Mat k m n)
      (l s : ℕ) (e : Fin l ≃ Fin m × C) (f : Fin s ≃ Fin n × C),
      rowRank (twistedModel φ σ (cyclicExpansion χ b T A e f)) =
        Fintype.card C * rowRank (twistedModel φ σ (subgroupSum T A))

def CyclicModelLimit : Prop :=
  ∀ (G : Type u) (k : Type v) (D : Type w) [Group G] [Field k] [DivisionRing D]
    (φ : MonoidAlgebra k G →+* D), IsHughesFree k G D φ →
    ∀ (I : Type z) (ω : Ultrafilter I) (d : I → ℕ) (σ : ∀ i, G → Mat k (d i) (d i)),
      IsMatrixModel ω d σ → ∃ r : SylvesterRank (MonoidAlgebra k G),
        (∀ m n (A : Mat (MonoidAlgebra k G) m n),
          Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / d i) ω (𝓝 (r.rank A))) ∧
        ∀ H : Subgroup G, H.FG → ∀ χ : H →* Multiplicative ℤ, Function.Surjective χ →
          CyclicInvariant r χ

def CyclicRegularLimit : Prop :=
  ∀ (G I : Type u) [Group G] (P : FiniteQuotientFamily G I) (ω : Ultrafilter I),
    P.Growing ω → ∀ (E : Type v) [DivisionRing E],
    ∃ r : SylvesterRank (MonoidAlgebra E G),
      (∀ m n (A : Mat (MonoidAlgebra E G) m n),
        Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) ω (𝓝 (r.rank A))) ∧
      ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
        ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant r χ

end Statements

end B0194

namespace B0194

universe u v w

namespace Statements

def DivisionClosureComparison : Prop :=
  ∀ (R : Type u) [Ring R] (T : Subring R) (r s : SylvesterRank R),
    (∀ m n (A : Mat R m n), (∀ i j, A i j ∈ T) → r.rank A ≤ s.rank A) →
    ∀ m n (A : Mat R m n), (∀ i j, A i j ∈ divisionClosure T) → r.rank A ≤ s.rank A

def DivisionRankExtension : Prop :=
  ∀ (R : Type u) (D : Type v) (S : Type w) [Ring R] [DivisionRing D] [Ring S]
    (φ : R →+* D) (ψ : R →+* S), Subfield.closure (Set.range φ) = ⊤ →
    ∀ r : SylvesterRank S,
      (∀ x : S, r.rank (Matrix.of fun (_ _ : Fin 1) => x) = 0 → x = 0) →
      (∀ x : S, r.rank (Matrix.of fun (_ _ : Fin 1) => x) = 1 → IsUnit x) →
      (∀ m n (A : Mat R m n), r.rank (A.map ψ) = rowRank (A.map φ)) →
      ∃! f : D →+* S, f.comp φ = ψ

def DivisionRankEquivalence : Prop :=
  ∀ (R : Type u) (D : Type v) (E : Type w) [Ring R] [DivisionRing D] [DivisionRing E]
    (φ : R →+* D) (ψ : R →+* E), Subfield.closure (Set.range φ) = ⊤ →
    Subfield.closure (Set.range ψ) = ⊤ →
    ((∀ m n (A : Mat R m n), rowRank (A.map φ) = rowRank (A.map ψ)) ↔
      ∃! f : D ≃+* E, f.toRingHom.comp φ = ψ)

end Statements

end B0194

namespace B0194.Statements

universe u v w

def HughesFreeCyclicCriterion : Prop :=
  ∀ (G : Type u) (E : Type v) (D : Type w) [Group G] [DivisionRing E] [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D), Function.Injective φ → Subfield.closure (Set.range φ) = ⊤ →
    (IsHughesFree E G D φ ↔ ∃ r : SylvesterRank (MonoidAlgebra E G),
      (∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = rowRank (A.map φ)) ∧
      ∀ H : Subgroup G, H.FG → ∀ χ : H →* Multiplicative ℤ, Function.Surjective χ →
        CyclicInvariant r χ)

end B0194.Statements

namespace B0194.Statements

universe u

def DivisionClosureLinearization : Prop :=
  ∀ (R : Type u) [Ring R] (T : Subring R) (m n : ℕ) (A : Mat R m n),
    (∀ i j, A i j ∈ divisionClosure T) →
    ∃ a b k : ℕ, ∃ B : Mat R a b, (∀ i j, B i j ∈ T) ∧
      ∀ r : SylvesterRank R, r.rank B = r.rank A + k

def IntegralDivisionClosure : Prop :=
  ∀ (R : Type u) [Ring R] (r : SylvesterRank R),
    (∀ x : R, r.rank (Matrix.of fun (_ _ : Fin 1) => x) = 0 → x = 0) →
    (∀ x : R, r.rank (Matrix.of fun (_ _ : Fin 1) => x) = 1 → IsUnit x) →
    ∀ T : Subring R,
      ((∀ m n (A : Mat R m n), (∀ i j, A i j ∈ T) → ∃ z : ℤ, r.rank A = z) ↔
        ∀ x : divisionClosure T, x ≠ 0 → IsUnit x)

def IntegralAverage : Prop :=
  ∀ (R : Type u) [Ring R] (r s : SylvesterRank R),
    (∀ m n (A : Mat R m n), ∃ z : ℤ, (r.rank A + s.rank A) / 2 = z) →
    ∀ m n (A : Mat R m n), r.rank A = s.rank A ∧ ∃ z : ℤ, r.rank A = z

end B0194.Statements

namespace B0194.Statements

open MonoidAlgebra

open scoped Classical

universe u v w

def DivisionClosureExtension : Prop :=
  ∀ (R : Type u) (U : Type v) (S : Type w) [Ring R] [Ring U] [Ring S]
    (φ : R →+* U) (ψ : R →+* S) (p : SylvesterRank U) (q : SylvesterRank S),
    (∀ y : S, q.rank (Matrix.of fun (_ _ : Fin 1) => y) = 0 → y = 0) →
    (∀ y : S, q.rank (Matrix.of fun (_ _ : Fin 1) => y) = 1 → IsUnit y) →
    (∀ m n (A : Mat R m n), p.rank (A.map φ) = q.rank (A.map ψ)) →
    ∃ f : divisionClosure φ.range →+* S,
      (∀ a (x : divisionClosure φ.range), x.val = φ a → f x = ψ a) ∧
      (∀ m n (A : Mat (divisionClosure φ.range) m n),
        p.rank (A.map Subtype.val) = q.rank (A.map f)) ∧
      ∀ g : divisionClosure φ.range →+* S,
        (∀ a (x : divisionClosure φ.range), x.val = φ a → g x = ψ a) → g = f

def CyclicDivisionClosure : Prop :=
  ∀ (G : Type u) (E : Type v) (U : Type w) [Group G] [DivisionRing E] [Ring U]
    (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U),
    (∀ n (A : Mat U n n), p.rank A = 0 → A = 0) →
    (∀ n (A : Mat U n n), p.rank A = n → IsUnit A) →
    ∀ (r : SylvesterRank (MonoidAlgebra E G)),
      (∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ)) →
      ∀ (H : Subgroup G) (χ : H →* Multiplicative ℤ), CyclicInvariant r χ →
      ∀ (C : Type) [Group C] [Fintype C] (b : Multiplicative ℤ →* C),
        let T := divisionClosure (φ.comp (mapDomainRingHom E H.subtype)).range
        ∃ f : T →+* Matrix C C U,
          (∀ (g : H) (a : E) (x : T), x.val = φ (single g.val a) →
            ∀ i j, f x i j = if b (χ g) * j = i then x.val else 0) ∧
          ∀ (x : T) (n : ℕ) (e : Fin n ≃ C),
            p.rank ((f x).submatrix e e) =
              Fintype.card C * p.rank (Matrix.of fun (_ _ : Fin 1) => x.val)

end B0194.Statements

namespace B0194.Statements

universe u

def ToeplitzProduct : Prop :=
  ∀ (U : Type u) [Ring U] (p : SylvesterRank U) (x y : ℤ → U) (a b : ℕ),
    (∀ i : ℤ, i < -(a : ℤ) → x i = 0) → (∀ i : ℤ, i < -(b : ℤ) → y i = 0) →
    ∀ n : ℕ,
      let L := fun f : ℤ → U => Matrix.of fun i j : Fin n => f ((i.val : ℤ) - j.val)
      let z := fun d : ℤ => ∑ k ∈ Finset.Icc (-(b : ℤ)) (d + a), x (d - k) * y k
      p.rank (L z - L x * L y) ≤ (a : ℝ) + b

def ToeplitzLowerBound : Prop :=
  ∀ (U : Type u) [Ring U] (p : SylvesterRank U) (x : ℤ → U) (d : ℤ),
    (∀ i : ℤ, i < d → x i = 0) → ∀ n : ℕ, d.natAbs ≤ n →
      ((n : ℝ) - d.natAbs) * p.rank (Matrix.of fun (_ _ : Fin 1) => x d) ≤
        p.rank (Matrix.of fun i j : Fin n => x ((i.val : ℤ) - j.val))

end B0194.Statements

namespace B0194

open MonoidAlgebra

universe u v w

namespace Statements

def LaurentRank : Prop :=
  ∀ (G : Type u) (E : Type v) (U : Type w) [Group G] [DivisionRing E] [Ring U]
    (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U),
    (∀ n (A : Mat U n n), p.rank A = 0 → A = 0) →
    (∀ n (A : Mat U n n), p.rank A = n → IsUnit A) →
    ∀ (r : SylvesterRank (MonoidAlgebra E G)),
      (∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ)) →
      ∀ (H : Subgroup G) (χ : H →* Multiplicative ℤ), CyclicInvariant r χ →
      ∀ (x : U) (X : ℤ → U), LaurentEvaluation φ χ x X →
        (X = 0 → x = 0) ∧ ∀ d : ℤ, (∀ i, i < d → X i = 0) →
          p.rank (Matrix.of fun (_ _ : Fin 1) => X d) ≤
            p.rank (Matrix.of fun (_ _ : Fin 1) => x) ∧ (IsUnit (X d) → IsUnit x)

end Statements

end B0194

namespace B0194.Statements

universe u v w

def LaurentInversion : Prop :=
  ∀ (G : Type u) (E : Type v) (U : Type w) [Group G] [DivisionRing E] [Ring U]
    (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U),
    (∀ n (A : Mat U n n), p.rank A = 0 → A = 0) →
    (∀ n (A : Mat U n n), p.rank A = n → IsUnit A) →
    ∀ (r : SylvesterRank (MonoidAlgebra E G)),
      (∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ)) →
      ∀ (H : Subgroup G) (χ : H →* Multiplicative ℤ), CyclicInvariant r χ →
      ∀ (x : U) (X : ℤ → U), LaurentEvaluation φ χ x X →
        (∀ (y : U) (Y : ℤ → U), LaurentEvaluation φ χ y Y → (x = y ↔ X = Y)) ∧
        (x ≠ 0 → ¬ IsUnit x → ∃ d : ℤ, X d ≠ 0 ∧ ¬ IsUnit (X d) ∧ ∀ i, i < d → X i = 0) ∧
        (x ≠ 0 → (∀ i, X i ≠ 0 → IsUnit (X i)) → ∃ (y : U) (Y : ℤ → U),
          x * y = 1 ∧ y * x = 1 ∧ LaurentEvaluation φ χ y Y ∧
            ∀ S : Subring U, (∀ i, X i ∈ S) → ∀ i, Y i ∈ divisionClosure S)

end B0194.Statements

namespace B0194.Statements

open Filter Topology MonoidAlgebra

universe u v w

def CyclicIntegrality : Prop :=
  ∀ (G : Type u) (E : Type v) (U : Type w) [Group G] [DivisionRing E] [Ring U]
    (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U),
    (∀ n (A : Mat U n n), p.rank A = 0 → A = 0) →
    (∀ n (A : Mat U n n), p.rank A = n → IsUnit A) →
    ∀ (r : SylvesterRank (MonoidAlgebra E G)),
      (∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ)) →
      (∀ H : Subgroup G, H ≠ ⊥ → H.FG →
        ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant r χ) →
      (∀ x ∈ divisionClosure φ.range, x ≠ 0 → IsUnit x) ∧
        ∀ m n (A : Mat (MonoidAlgebra E G) m n), ∃ z : ℤ, r.rank A = z

def IntegralRegularLimit : Prop :=
  ∀ (G I : Type u) [Group G] (P : FiniteQuotientFamily G I) (ω : Ultrafilter I),
    P.Growing ω → ∀ (E : Type v) [DivisionRing E] (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
      ∃ z : ℤ, Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) ω (𝓝 (z : ℝ))

end B0194.Statements

namespace B0194.Statements

open Filter Topology MonoidAlgebra

universe u v w z

def CyclicHughesFree : Prop :=
  ∀ (G : Type u) (E : Type v) (U : Type w) [Group G] [DivisionRing E] [Ring U]
    (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U),
    (∀ n (A : Mat U n n), p.rank A = 0 → A = 0) →
    (∀ n (A : Mat U n n), p.rank A = n → IsUnit A) →
    ∀ r : SylvesterRank (MonoidAlgebra E G),
    (∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ)) →
    (∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant r χ) →
    Function.Injective φ ∧
      (∀ (H : Subgroup G) (χ : H →* Multiplicative ℤ), CyclicInvariant r χ) ∧
      ∃ (D : Type w) (_ : DivisionRing D) (ψ : MonoidAlgebra E G →+* D),
        IsHughesFree E G D ψ ∧
        ∀ m n (A : Mat (MonoidAlgebra E G) m n), p.rank (A.map φ) = rowRank (A.map ψ)

def ScalarExtensionModels : Prop :=
  ∀ (G I : Type u) (k K : Type v) (D : Type w) (L : Type z)
    [Group G] [Field k] [Field K] [DivisionRing D] [DivisionRing L] (i : k →+* K)
    (φ : MonoidAlgebra k G →+* D) (ψ : MonoidAlgebra K G →+* L),
    IsHughesFree k G D φ → IsHughesFree K G L ψ → LocallyIndicable G →
    ∀ (ω : Ultrafilter I) (d : I → ℕ) (σ : ∀ j, G → Mat K (d j) (d j)),
      IsMatrixModel ω d σ → ∀ m n (A : Mat (MonoidAlgebra k G) m n),
        Tendsto (fun j => (rowRank (twistedModel ψ (σ j)
          (A.map (mapRingHom G i))) : ℝ) / d j) ω (𝓝 (rowRank (A.map φ) : ℝ))

def GrowingAugmentation : Prop :=
  ∀ (G I : Type u) [Group G] (P : FiniteQuotientFamily G I) (l : Filter I) [l.NeBot],
    P.Growing l →
    (∀ k : Subfield ℂ, (∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A) →
      DominatesModelLimits k G (tauFun k G) ∧
      ∀ (Q : Type v) [Group Q] (q : G →* Q), Function.Surjective q → IsSofic Q →
        ∀ m n (A : Mat (MonoidAlgebra k G) m n), tau k (A.map (mapDomain q)) ≤ tau k A) ∧
    ((∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), (augRank A : ℝ) ≤ vnRank A) →
      DominatesModelLimits ℂ G (fun _ _ A => vnRank A) ∧
      ∀ (Q : Type v) [Group Q] (q : G →* Q), Function.Surjective q →
        HasUnitaryRankApproximations Q → ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n),
          vnRank (A.map (mapDomain q)) ≤ vnRank A)

def GrowingIntegralTwists : Prop :=
  ∀ (G I : Type u) [Group G] (P : FiniteQuotientFamily G I) (l : Filter I) [l.NeBot],
    P.Growing l →
    (IsMaximalRank (tauFun ⊤ G) ∨ ∀ m n (A : Mat (MonoidAlgebra (⊤ : Subfield ℂ) G) m n),
      (augRank A : ℝ) ≤ tau ⊤ A) →
    IntegralRanks G ∧ (∀ k : Subfield ℂ, CenterValuedAtiyah k G) ∧
      ∀ (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ), Twists π ∧ BettiTwists π

end B0194.Statements

namespace B0194.Statements

open MonoidAlgebra

universe u v w z t

def SylvesterRankRealization : Prop :=
  ∀ (R : Type u) [Ring R] (r : SylvesterRank R),
    ∃ (U : Type (u + 1)) (_ : Ring U) (φ : R →+* U) (p : SylvesterRank U),
      (∀ m n (A : Mat R m n), p.rank (A.map φ) = r.rank A) ∧
      (∀ m n (A : Mat U m n), p.rank A = 0 → A = 0) ∧
      (∀ n (A : Mat U n n), p.rank A = n → IsUnit A)

def CyclicInvariantRank : Prop :=
  ∀ (G : Type u) (E : Type v) [Group G] [DivisionRing E]
    (r : SylvesterRank (MonoidAlgebra E G)),
    (∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant r χ) →
    ∃ (D : Type (max u v + 1)) (_ : DivisionRing D) (ψ : MonoidAlgebra E G →+* D),
      IsHughesFree E G D ψ ∧
        ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = rowRank (A.map ψ)

def LocallyIndicableRanks : Prop :=
  ∀ (G : Type u) [Group G], LocallyIndicable G →
    IntegralRanks G ∧ (∀ k : Subfield ℂ, CenterValuedAtiyah k G) ∧
    (∀ (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ), Twists π ∧ BettiTwists π) ∧
    ∀ k : Subfield ℂ, ∃ (D : Type (u + 1)) (_ : DivisionRing D) (ψ : MonoidAlgebra k G →+* D),
      IsHughesFree k G D ψ ∧
        ∀ m n (A : Mat (MonoidAlgebra k G) m n), tau k A = rowRank (A.map ψ)

def AugmentationScalarExtension : Prop :=
  ∀ (G : Type u) (k : Type v) (K : Type w) (D : Type z) (F : Type t)
    [Group G] [Field k] [Field K] [Algebra k K] [DivisionRing D] [DivisionRing F]
    (φ : MonoidAlgebra k G →+* D) (ψ : MonoidAlgebra K G →+* F),
    IsHughesFree k G D φ → IsHughesFree K G F ψ → LocallyIndicable G →
    (∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ rowRank (A.map φ)) →
      ∀ m n (A : Mat (MonoidAlgebra K G) m n), (augRank A : ℝ) ≤ rowRank (A.map ψ)

end B0194.Statements

namespace B0194

universe u

namespace Statements

def IndicableTreeSeries : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G), (∀ x, LocallyIndicable (T.stab x)) →
    (∀ x y, T.graph.Adj x y → IsAmenable (T.stab x) ∨
      HasCoamenableSeries ((T.stab y).subgroupOf (T.stab x))) →
    IsTorsionFree G ∧ IntegralRanks G ∧ ∀ k : Subfield ℂ, CenterValuedAtiyah k G

def VirtuallyIndicableRanks : Prop :=
  ∀ (G : Type u) [Group G] (H : Subgroup G), LocallyIndicable H →
    (H.FiniteIndex → ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n),
      ∃ z : ℤ, (H.index : ℝ) * vnRank A = z) ∧
    (IsCoamenable H → ∀ (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      Twists π ∧ BettiTwists π)

end Statements

end B0194

namespace B0194.Statements

open MonoidAlgebra Filter Topology

universe u v w z

def CyclicRankDomination : Prop :=
  ∀ (G : Type u) (E : Type v) [Group G] [DivisionRing E]
    (p : SylvesterRank (MonoidAlgebra E G)) (H : Subgroup G) (χ : H →* Multiplicative ℤ),
    ∃ r : SylvesterRank (MonoidAlgebra E H),
      (∀ m n (A : Mat (MonoidAlgebra E H) m n),
        p.rank (A.map (mapDomain H.subtype)) ≤ r.rank A) ∧
      ∀ K : Subgroup H, CyclicInvariant r (χ.comp K.subtype)

def HughesFreeMaximality : Prop :=
  ∀ (G : Type u) (E : Type v) (D : Type w) [Group G] [DivisionRing E] [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D), LocallyIndicable G → IsHughesFree E G D φ →
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra E G) m n) => (rowRank (A.map φ) : ℝ)) ∧
    ∀ p : SylvesterRank (MonoidAlgebra E G),
      (∀ n (B : Mat (MonoidAlgebra E G) n n), IsUnit (B.map φ) → p.rank B = n) →
      ∀ m n (A : Mat (MonoidAlgebra E G) m n), p.rank A = rowRank (A.map φ)

def IndicableMaximality : Prop :=
  ∀ (G : Type u) [Group G],
    (∀ H : Subgroup G, IsCoamenable H → LocallyIndicable H →
      ∀ k : Subfield ℂ, IsMaximalRank (tauFun k G)) ∧
    (VirtuallyLocallyIndicable G →
      (∀ H : Subgroup G, ∀ k : Subfield ℂ, IsMaximalRank (tauFun k H)) ∧
      ∀ (r : ℕ) (q : FreeGroup (Fin r) →* G), MarkedApproximation q)

def IndicableMarkedConvergence : Prop :=
  ∀ (F : Type u) (G : Type v) [Group F] [Group G] (I : Type w) (Q : I → Type z)
    [∀ i, Group (Q i)] (q : F →* G) (p : ∀ i, F →* Q i) (l : Filter I),
    (∀ g, ∀ᶠ i in l, p i g = 1 ↔ q g = 1) →
    (∃ H : Subgroup q.range, IsCoamenable H ∧ LocallyIndicable H) →
    ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n),
      Tendsto (fun i => vnRank (A.map (mapDomain (p i)))) l (𝓝 (vnRank (A.map (mapDomain q))))

end B0194.Statements

namespace B0194

universe u v w z

namespace Statements

def MaximalDivisionRankLocalization : Prop :=
  ∀ (R : Type u) (D : Type v) [Ring R] [DivisionRing D] (φ : R →+* D),
    Subfield.closure (Set.range φ) = ⊤ →
    ∃ (L : Type u) (_ : Ring L) (i : R →+* L) (f : L →+* D),
      IsMatrixLocalization.{u, v, u, z} φ i ∧ f.comp i = φ ∧ Function.Surjective f ∧
      let M := IsMaximalRank (fun m n (A : Mat R m n) => (rowRank (A.map φ) : ℝ))
      (M ↔ ∃! _ : SylvesterRank L, True) ∧ (M → DivisionRankFactorization f)

def HughesFreeLocalization : Prop :=
  ∀ (G : Type u) (E : Type v) (D : Type w) [Group G] [DivisionRing E] [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D), LocallyIndicable G → IsHughesFree E G D φ →
    ∃ (L : Type (max u v)) (_ : Ring L) (i : MonoidAlgebra E G →+* L) (f : L →+* D),
      IsMatrixLocalization.{max u v, w, max u v, z} φ i ∧ f.comp i = φ ∧ Function.Surjective f ∧
      (∃! _ : SylvesterRank L, True) ∧ DivisionRankFactorization f

end Statements

end B0194

namespace B0194.Statements

universe u v w z

def MaximalRankDerivations : Prop :=
  ∀ (R : Type u) (D : Type v) [Ring R] [DivisionRing D] (φ : R →+* D),
    Subfield.closure (Set.range φ) = ⊤ →
    IsMaximalRank (fun m n (A : Mat R m n) => (rowRank (A.map φ) : ℝ)) →
    ∀ (S : Type w) [Ring S] (p : SylvesterRank S),
      (∀ n (A : Mat S n n), p.rank A = 0 → A = 0) →
      (∀ n (A : Mat S n n), p.rank A = n → IsUnit A) →
      ∀ (m n : ℕ) [NeZero m] [NeZero n] (f : D →+* Mat S m m) (g : D →+* Mat S n n)
        (d : R →+ Mat S m n), (∀ x y, d (x * y) = f (φ x) * d y + d x * g (φ y)) →
      ∃! e : D →+ Mat S m n, (∀ x y, e (x * y) = f x * e y + e x * g y) ∧
        ∀ r, e (φ r) = d r

def HughesFreeMatrixDerivations : Prop :=
  ∀ (G : Type u) (E : Type v) (D : Type w) [Group G] [DivisionRing E] [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D), LocallyIndicable G → IsHughesFree E G D φ →
    ∀ (F : Type z) [DivisionRing F] (m n : ℕ) [NeZero m] [NeZero n]
      (f : D →+* Mat F m m) (g : D →+* Mat F n n) (d : MonoidAlgebra E G →+ Mat F m n),
      (∀ x y, d (x * y) = f (φ x) * d y + d x * g (φ y)) →
      ∃! e : D →+ Mat F m n, (∀ x y, e (x * y) = f x * e y + e x * g y) ∧
        ∀ r, e (φ r) = d r

end B0194.Statements

namespace B0194.Statements

open MonoidAlgebra

universe u v w

def LaurentSpecialization : Prop :=
  ∀ (G : Type u) (E : Type v) (D : Type w) [Group G] [DivisionRing E] [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D) (H : Subgroup G) (χ : H →* Multiplicative ℤ)
    (x : D) (X : ℤ → D), LaurentEvaluation φ χ x X →
    ∀ K : Subfield D, (∀ i, X i ∈ K) → x ∈ K

def RetractCentralizer : Prop :=
  ∀ (M : Type u) (E : Type v) (D : Type w) [Group M] [DivisionRing E] [DivisionRing D]
    (φ : MonoidAlgebra E M →+* D), IsHughesFree E M D φ → LocallyIndicable M →
    ∀ (G : Subgroup M) (p : M →* G), (∀ t : G, p t = t) →
    ∀ c : M, p c = 1 →
    ∀ x ∈ Subfield.closure (Set.range (φ.comp (mapDomainRingHom E G.subtype))),
      Commute x (φ (single c 1)) ↔ x ∈ Subfield.closure
        {y | ∃ t : G, Commute t.val c ∧ ∃ e : E, y = φ (single t.val e)}

def SubgroupCentralizers : Prop :=
  ∀ (G : Type u) [Group G], LocallyIndicable G →
    ∃ (M : Type u) (_ : Group M) (V : Subgroup M), LocallyIndicable M ∧ Nonempty (G ≃* V) ∧
      ∀ H : Subgroup V, ∃ c : M, (∀ t : V, Commute t.val c ↔ t ∈ H) ∧
        ∀ (E : Type v) (D : Type w) [DivisionRing E] [DivisionRing D]
          (φ : MonoidAlgebra E M →+* D), IsHughesFree E M D φ →
          ∀ x ∈ Subfield.closure (Set.range (φ.comp (mapDomainRingHom E V.subtype))),
          Commute x (φ (single c 1)) ↔ x ∈ Subfield.closure
            {y | ∃ t : V, t ∈ H ∧ ∃ e : E, y = φ (single t.val e)}

end B0194.Statements

namespace B0194

universe u

namespace Statements

def InducedProjectedSolutions : Prop :=
  ∀ (H G : Type u) [Group H] [Group G] (i : H →* G), Function.Injective i →
    (∀ S : Finset G, ∃ L : Subgroup G, (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) →
    ∀ (ι : Type u) [Fintype ι] (X : Submodule ℂ (L2 (ι × H))) (Y : Submodule ℂ (L2 (ι × G))),
      TreeAction.IsInvariantSpace X → IsInducedSpace i X Y →
      (IsProjectedSolution Y ↔ IsProjectedSolution X)

def VirtuallyIndicableTreeRanks : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G), (∀ v, VirtuallyLocallyIndicable (T.stab v)) →
    rankGroup ⊤ G = (⨆ v, rankGroup ⊤ (T.stab v)) ∧
    (∀ d : ℕ, 0 < d →
      ((∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z) ↔
        ∀ v m n (A : Mat (MonoidAlgebra ℂ (T.stab v)) m n),
          ∃ z : ℤ, (d : ℝ) * vnRank A = z)) ∧
    ((∀ v, CenterValuedAtiyah ⊤ (T.stab v)) → CenterValuedAtiyah ⊤ G)

def LocalTreeRanks : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v, (∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
        (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨
      ∀ w, T.graph.Adj v w → HasCoamenableSeries ((T.stab w).subgroupOf (T.stab v))) →
    ((∀ v, IntegralRanks (T.stab v)) →
      IntegralRanks G ∧ ∀ k : Subfield ℂ, CenterValuedAtiyah k G) ∧
    ((∀ v, (∃ d, IsLcmFiniteSubgroupOrders (T.stab v) d) ∧ CenterValuedAtiyah ⊤ (T.stab v)) →
      CenterValuedAtiyah ⊤ G ∧ ∀ k : Subfield ℂ, rankGroup k G = AddSubgroup.closure
        {x | ∃ H : Subgroup G, Finite H ∧ 1 / (Nat.card H : ℝ) = x})

end Statements

end B0194

namespace B0194

open Filter Topology MonoidAlgebra

universe u v w z

namespace Statements

def LargestCompatibleRank : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v, (∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
        (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨
      ∀ w, T.graph.Adj v w → HasCoamenableSeries ((T.stab w).subgroupOf (T.stab v))) →
    ∀ p : SylvesterRank (MonoidAlgebra ℂ G),
      (∀ v m n (A : Mat (MonoidAlgebra ℂ (T.stab v)) m n),
        p.rank (A.map (mapDomain (T.stab v).subtype)) = vnRank A) →
      ∀ m n (M : Mat (MonoidAlgebra ℂ G) m n), p.rank M ≤ vnRank M

def VertexRankConvergence : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v, (∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
        (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨
      ∀ w, T.graph.Adj v w → HasCoamenableSeries ((T.stab w).subgroupOf (T.stab v))) →
    ∀ (F : Type v) [Group F] (I : Type w) (Q : I → Type z) [∀ i, Group (Q i)]
      (q : F →* G) (p : ∀ i, F →* Q i) (l : Filter I), Function.Surjective q →
      (∀ g, ∀ᶠ i in l, p i g = 1 ↔ q g = 1) →
      (ConvergesInRank q p l ↔ ∀ v, ConvergesInRank (q.comp ((T.stab v).comap q).subtype)
        (fun i => (p i).comp ((T.stab v).comap q).subtype) l)

def LocalTreeApproximation : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v, ∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
      (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) →
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ G) m n) => vnRank A) ∧
    (∀ H : Subgroup G, IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ H) m n) => vnRank A)) ∧
    ∀ (F : Type v) [Group F] (I : Type w) (Q : I → Type z) [∀ i, Group (Q i)]
      (q : F →* G) (p : ∀ i, F →* Q i) (l : Filter I),
      (∀ g, ∀ᶠ i in l, p i g = 1 ↔ q g = 1) → ConvergesInRank q p l

end Statements

end B0194

namespace B0194.Statements

open Filter MonoidAlgebra

universe u v w z

def TreeTwistBound : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G) (d : ℕ)
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
    (∀ v, (∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
        (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨
      (∀ w, T.graph.Adj v w → HasCoamenableSeries ((T.stab w).subgroupOf (T.stab v))) ∧
        Twists (π.comp (T.stab v).subtype)) →
    ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank (twist π A) ≤ d * vnRank A

def LocalTreeTwist : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G) (d : ℕ)
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
    (∀ v, (∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
        (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨
      (∀ w, T.graph.Adj v w → T.stab v ≤ T.stab w) ∧ Twists (π.comp (T.stab v).subtype)) →
    Twists π ∧ BettiTwists π

def FreeQuotientRank : Prop :=
  ∀ (G α : Type u) [Group G] (q : G →* FreeGroup α) (p : SylvesterRank (MonoidAlgebra ℂ G)),
    (∀ m n (A : Mat (MonoidAlgebra ℂ q.ker) m n),
      p.rank (A.map (mapDomain q.ker.subtype)) = vnRank A) →
    ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), p.rank A ≤ vnRank A

def FreeSeriesRanks : Prop :=
  ∀ (H G : Type u) [Group H] [Group G] (i : H →* G), HasFreeSeries i →
    (∀ d : ℕ, 0 < d →
      ((∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z) ↔
        ∀ m n (A : Mat (MonoidAlgebra ℂ H) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z)) ∧
    (∀ p : SylvesterRank (MonoidAlgebra ℂ G),
      (∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A ≤ p.rank A) →
      (∀ m n (A : Mat (MonoidAlgebra ℂ H) m n), p.rank (A.map (mapDomain i)) = vnRank A) →
      ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), p.rank A = vnRank A) ∧
    ∀ (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      Twists (π.comp i) → Twists π ∧ BettiTwists π

def FreeSeriesApproximation : Prop :=
  ∀ (H G : Type u) [Group H] [Group G] (i : H →* G), HasFreeSeries i →
    ∀ (F : Type v) [Group F] (I : Type w) (Q : I → Type z) [∀ j, Group (Q j)]
      (q : F →* G) (p : ∀ j, F →* Q j) (l : Filter I), Function.Surjective q →
      (∀ g, ∀ᶠ j in l, p j g = 1 ↔ q g = 1) →
      (ConvergesInRank q p l ↔ ConvergesInRank (q.comp (i.range.comap q).subtype)
        (fun j => (p j).comp (i.range.comap q).subtype) l)

end B0194.Statements

namespace B0194.Statements

universe u

def RectangularInverseRealization : Prop :=
  ∀ (R : Type u) [Ring R] (r : SylvesterRank R),
    ∃ (U : Type (u + 1)) (_ : Ring U) (φ : R →+* U) (p : SylvesterRank U),
      (∀ m n (A : Mat R m n), p.rank (A.map φ) = r.rank A) ∧
      (∀ m n (A : Mat U m n), p.rank A = 0 → A = 0) ∧
      (∀ n (A : Mat U n n), p.rank A = n → IsUnit A) ∧
      ∀ m n (A : Mat R m n) (E : Mat R m m) (F : Mat R n n),
        E * A = A → A * F = A → r.rank E = r.rank A → r.rank F = r.rank A →
        ∃ B : Mat U n m, A.map φ * B = E.map φ ∧ B * A.map φ = F.map φ

def TriangularMatrixRank : Prop :=
  ∀ (R : Type u) [Ring R] (D : TriangularSystem R), 0 < D.normalization →
    ∃ r : SylvesterRank R, ∀ m n (A : Mat R m n),
      let d := (∑ e, (D.edgeRank e).rank (A.map (D.edge e))) +
        ∑ v, (D.vertexRank v).rank (A.map (D.vertex v))
      let a := D.normalization * r.rank A
      d ≤ a ∧ ((∀ i, A.map (D.arrow i) = 0) → a = d) ∧
        ∀ s : Finset D.I, (∀ i ∈ s, D.Compatible i) → Set.InjOn D.source s →
          Set.InjOn D.target s →
          let b := ∑ i ∈ s, (D.vertexRank (D.target i)).rank (A.map (D.arrow i))
          b ≤ a ∧ ((∀ e, A.map (D.edge e) = 0) → (∀ v, A.map (D.vertex v) = 0) →
            (∀ i ∉ s, A.map (D.arrow i) = 0) → a = b)

end B0194.Statements

namespace B0194

open Matrix

universe u v

namespace Statements

def MinimumIntersection : Prop :=
  ∀ (S T : Type u) [Ring S] [Ring T] (f : S →+* T) (p : SylvesterRank S) (q : SylvesterRank T),
    (∀ m n (A : Mat S m n), q.rank (A.map f) = p.rank A) →
    ∃ (U : Type (u + 1)) (_ : Ring U) (r : SylvesterRank U) (g h : T →+* U),
      g.comp f = h.comp f ∧
      (∀ m n (X : Mat T m n), r.rank (X.map g) = q.rank X) ∧
      (∀ m n (X : Mat T m n), r.rank (X.map h) = q.rank X) ∧
      ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix ι κ T)
        (B : Matrix ι μ T),
        let d := intersectionDimension r (A.map g) (B.map g) (A.map h) (B.map h)
        IsLUB {t | ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β)
          (C : Matrix α κ S) (D : Matrix α β S),
          t = 2 * intersectionDimension q (C.map f) (D.map f) A B - systemDimension p C D} d ∧
        ∀ (V : Type v) [Ring V] (s : SylvesterRank V) (a b : T →+* V),
          a.comp f = b.comp f →
          (∀ m n (X : Mat T m n), s.rank (X.map a) = q.rank X) →
          (∀ m n (X : Mat T m n), s.rank (X.map b) = q.rank X) →
          d ≤ intersectionDimension s (A.map a) (B.map a) (A.map b) (B.map b)

end Statements

end B0194

namespace B0194.Statements

universe u

def GreatestAmalgamatedRank : Prop :=
  ∀ (S T R : Type u) [Ring S] [Ring T] [Ring R] (f : S →+* T) (a b : T →+* R),
    a.comp f = b.comp f → Subring.closure ((a.range : Set R) ∪ b.range) = ⊤ →
    (∀ (U : Type (u + 1)) [Ring U] (g h : T →+* U), g.comp f = h.comp f →
      ∃ L : R →+* U, L.comp a = g ∧ L.comp b = h) →
    ∀ q : SylvesterRank T,
      let compatible := fun r : SylvesterRank R =>
        (∀ m n (A : Mat T m n), r.rank (A.map a) = q.rank A) ∧
        (∀ m n (A : Mat T m n), r.rank (A.map b) = q.rank A)
      ∃ r : SylvesterRank R, compatible r ∧ ∀ s : SylvesterRank R, compatible s →
        ∀ m n (A : Mat R m n), s.rank A ≤ r.rank A

end B0194.Statements

namespace B0194.Statements

open Filter MonoidAlgebra

universe u v w z

def ComplexCenterClassT : Prop :=
  ∀ (G : Type u) [Group G], ClassT G → ∀ d : ℕ, IsLcmFiniteSubgroupOrders G d →
    CenterValuedAtiyah ⊤ G ∧
      (((∀ g : G, g ≠ 1 → (Set.range fun h : G => h * g * h⁻¹).Infinite) ∨
        (∀ H : Subgroup G, Finite H → ∀ g : H, g⁻¹ = g)) →
        ∀ k : Subfield ℂ, CenterValuedAtiyah k G)

def GraphClassTransfer : Prop :=
  ∀ (G H : Type u) [Group G] [Group H], ClassLPlus G → ∀ f : H →* G,
    LocallyIndicable f.ker →
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ H) m n) => vnRank A) ∧
    (∀ d : ℕ, ∀ π : H →* Matrix.GeneralLinearGroup (Fin d) ℂ, Twists π ∧ BettiTwists π) ∧
    ∀ (F : Type v) [Group F] (I : Type w) (Q : I → Type z) [∀ i, Group (Q i)]
      (q : F →* H) (p : ∀ i, F →* Q i) (l : Filter I),
      (∀ x, ∀ᶠ i in l, p i x = 1 ↔ q x = 1) → ConvergesInRank q p l

def ComplexRelativeTransfer : Prop :=
  ∀ (G H : Type u) [Group G] [Group H], ClassB H → ∀ f : G →* H,
    (∀ p : SylvesterRank (MonoidAlgebra ℂ G),
      (∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A ≤ p.rank A) →
      (∀ m n (A : Mat (MonoidAlgebra ℂ f.ker) m n),
        p.rank (A.map (mapDomain f.ker.subtype)) = vnRank A) →
      ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), p.rank A = vnRank A) ∧
    (∀ (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      Twists (π.comp f.ker.subtype) → Twists π ∧ BettiTwists π) ∧
    ∀ (F : Type v) [Group F] (I : Type w) (Q : I → Type z) [∀ j, Group (Q j)]
      (q : F →* G) (p : ∀ j, F →* Q j) (l : Filter I),
      (∀ x, ∀ᶠ j in l, p j x = 1 ↔ q x = 1) →
      (ConvergesInRank q p l ↔ ConvergesInRank (q.comp (f.ker.comap q).subtype)
        (fun j => (p j).comp (f.ker.comap q).subtype) l)

end B0194.Statements

namespace B0194.Statements

universe u v

def AmenableClassExtensions : Prop :=
  (∀ (G : Type (max u v)) (H : Type v) [Group G] [Group H], ClassB H →
    ∀ f : G →* H, ClassB f.ker → ClassB G) ∧
  ∀ (G : Type u) [Group G] (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
    ClassB π.range → Twists π ∧ BettiTwists π

end B0194.Statements

namespace B0194

open Filter Topology MonoidAlgebra

universe u v w z

namespace Statements

open CommutingActions

def CommutingActionApproximation : Prop :=
  ∀ (G : Type w) [Group G], ClassLPlus G → ∀ (F : Type v) [Group F] (I : Type z)
    (q : F →* G) (X : I → CommutingActions.{u} F) (l : Filter I),
      Approximates q X l → Converges q X l

def RelativeCommutingActions : Prop :=
  ∀ (G H : Type w) [Group G] [Group H], ClassB H → ∀ f : G →* H,
    (HasApproximation.{u,w} f.ker → HasApproximation.{u,w} G) ∧
    ∀ (F : Type v) [Group F] (I : Type z) (q : F →* G)
      (X : I → CommutingActions.{u} F) (l : Filter I), Approximates q X l →
      (Converges q X l ↔ Converges (q.comp (f.ker.comap q).subtype)
        (fun j => (X j).restrict (f.ker.comap q).subtype) l)

end Statements

end B0194

namespace B0194

open Filter Topology MonoidAlgebra ContinuousLinearMap

open scoped InnerProductSpace InnerProduct Classical

universe u v w z

namespace Statements

open TracialRepresentation

def TracialApproximation : Prop :=
  ∀ (G : Type w) [Group G] (F : Type v) [Group F] (I : Type z)
    (q : F →* G) (Y : I → TracialRepresentation.{u} F) (l : Filter I),
      Approximates q Y l → (ClassLPlus G → Converges q Y l) ∧
      ∀ (H : Type w) [Group H], ClassB H → ∀ f : G →* H,
        (Converges q Y l ↔ Converges (q.comp (f.ker.comap q).subtype)
          (fun j => (Y j).restrict (f.ker.comap q).subtype) l)

end Statements

end B0194

namespace B0194

open Filter Topology

universe u

variable {G I : Type u} [Group G]

namespace Statements

def CompletionAbelianization : Prop :=
  ∀ (G I : Type u) [Group G] (P : FiniteQuotientFamily G I) (l : Filter I) [l.NeBot],
    (∀ j, ∀ᶠ i in l, (P.π i).ker ≤ (P.π j).ker) → ∀ H : Subgroup G,
      Tendsto (fun i => Nat.card (Group.Abelianization (H.map (P.π i)))) l atTop ↔
        Infinite (P.completionAbelianization H)

end Statements

end B0194

namespace B0194.Statements

open Filter Topology

universe u v

def CompactAbelianization : Prop :=
  ∀ (K I : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (P : FiniteQuotientFamily K I) (l : Filter I) [l.NeBot],
    (∀ i, IsOpen ((P.π i).ker : Set K)) → (⨅ i, (P.π i).ker) = ⊥ →
    (∀ j, ∀ᶠ i in l, (P.π i).ker ≤ (P.π j).ker) → ∀ H : Subgroup K,
      Tendsto (fun i => Nat.card (Group.Abelianization (H.map (P.π i)))) l atTop ↔
        Infinite (H.topologicalClosure ⧸ (commutator H.topologicalClosure).topologicalClosure)

def CompactAbelianImages : Prop :=
  ∀ (K I : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (P : FiniteQuotientFamily K I) (l : Filter I) [l.NeBot],
    (∀ i, IsOpen ((P.π i).ker : Set K)) → (⨅ i, (P.π i).ker) = ⊥ →
    (∀ j, ∀ᶠ i in l, (P.π i).ker ≤ (P.π j).ker) →
    (∀ S : Subgroup K, S ≠ ⊥ → S.FG →
      ∃ (A : Type v) (_ : CommGroup A) (_ : TopologicalSpace A) (_ : IsTopologicalGroup A)
        (_ : T2Space A) (_ : Infinite A) (q : S.topologicalClosure →* A),
        Continuous q ∧ Function.Surjective q) →
    ∀ (G : Type u) [Group G] (f : G →* K), Function.Injective f →
      ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
        Tendsto (fun i => Nat.card (Group.Abelianization (H.map ((P.π i).comp f)))) l atTop

end B0194.Statements

namespace B0194

open Filter Topology

universe u v

namespace Statements

def FreeProPLifting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type u) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F], IsFreeProP p F → ∀ (H : Subgroup F)
    (Q : Type u) [Group Q] [Finite Q] (q : F →* Q),
    (∃ n : ℕ, Nat.card Q = p ^ n) → IsOpen (q.ker : Set F) →
    ∀ (A B : Type u) [Group A] [Group B] [Finite A] [Finite B],
    (∃ n : ℕ, Nat.card A = p ^ n) → (∃ n : ℕ, Nat.card B = p ^ n) →
    ∀ (e : A →* B), Function.Surjective e → ∀ f : H.map q →* B,
      ∃ g : H →* A, IsOpen (g.ker : Set H) ∧ e.comp g = f.comp (q.subgroupMap H)

def FreeProPAbelianImages : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K I : Type u) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (A : Type v) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] (q : K →* A), Continuous q → IsTorsionFree A →
    IsFreeProP p q.ker → ∀ (P : FiniteQuotientFamily K I) (l : Filter I) [l.NeBot],
    (∀ i, IsOpen ((P.π i).ker : Set K)) → (⨅ i, (P.π i).ker) = ⊥ →
    (∀ j, ∀ᶠ i in l, (P.π i).ker ≤ (P.π j).ker) →
    ∀ (G : Type u) [Group G] (f : G →* K), Function.Injective f →
      ∀ H : Subgroup G, H ≠ ⊥ →
        Tendsto (fun i => Nat.card (Group.Abelianization (H.map ((P.π i).comp f)))) l atTop

end Statements

end B0194

namespace B0194

universe u v w

namespace Statements

def LocalizationMatrixFractions : Prop :=
  ∀ (R : Type u) (D : Type v) (L : Type w) [Ring R] [Ring D] [Ring L]
    (φ : R →+* D) (i : R →+* L), IsMatrixLocalization.{u,v,w,w} φ i →
    ∀ (f : L →+* D), f.comp i = φ →
      (∀ m n (M : Mat L m n), HasMatrixFraction i M) ∧
      (∀ n (M : Mat L n n), IsUnit (M.map f) ↔ IsUnit M) ∧
      (∀ n (E : Mat L n n), E * E = E → E.map f = 0 → E = 0)

end Statements

end B0194

namespace B0194.Statements

universe u v w

def LocalizationProjectiveFactorization : Prop :=
  ∀ (R : Type u) (D : Type v) (L : Type w) [Ring R] [Ring D] [Ring L]
    (φ : R →+* D) (i : R →+* L), IsMatrixLocalization.{u,v,w,w} φ i →
    ∀ (f : L →+* D), f.comp i = φ → ∀ ρ : SylvesterRank D,
    (∀ m n (A : Mat D m n), ρ.rank A = 0 → A = 0) →
    ∀ k n (E : Mat L k k) (X : Mat L n k) (Y : Mat L k n) (V : Mat L n n),
    E * E = E → X * E = X → E * Y = Y → X * Y * V = 1 → V * (X * Y) = 1 →
    ρ.rank (E.map f) ≤ n →
      E = Y * V * X ∧ ∀ a b (B : Mat L a k) (C : Mat L k b), B * E = B → E * C = C →
        B * C - B * Y * V * (X * C) = 0

end B0194.Statements

namespace B0194.Statements

universe u

def LocalFinitenessAndUnits : Prop :=
  ∀ (G : Type u) [Group G] (k : Subfield ℂ),
    let F := ∀ S : Finset G, ∃ H : Subgroup G, (∀ g ∈ S, g ∈ H) ∧ Finite H
    (F ↔ ∀ m n (A : Mat (MonoidAlgebra k G) m n),
      ∃ B : Mat (MonoidAlgebra k G) n m, A * B * A = A) ∧
    (F ↔ ∀ n (A : Mat (MonoidAlgebra k G) n n), tau k A = n → IsUnit A) ∧
    (¬F → ∃ x : MonoidAlgebra k G, augmentation x = 0 ∧
      tau k (Matrix.of fun (_ _ : Fin 1) => x) = 1)

end B0194.Statements

namespace B0194.Statements

open Matrix

universe u v w

def LocalizationInjectivity : Prop :=
  ∀ (R : Type u) (D : Type v) (L : Type w) [Ring R] [Ring D] [Ring L]
    (φ : R →+* D) (i : R →+* L), IsMatrixLocalization.{u,v,w,w} φ i →
    ∀ (f : L →+* D), f.comp i = φ → ∀ ρ : SylvesterRank D,
    (∀ m n (A : Mat D m n), ρ.rank A = 0 → A = 0) →
    (Function.Injective f ↔ ∀ (m n : ℕ) (γ : Type) [Fintype γ] [DecidableEq γ]
      (A : Mat R m n) (B : Matrix (Fin m) γ R) (C : Matrix γ (Fin n) R) (U : Matrix γ γ R),
      IsUnit (U.map φ) →
      ρ.rank (((fromBlocks A B C U).map φ).submatrix (Fintype.equivFin _).symm
        (Fintype.equivFin _).symm) = Fintype.card γ →
      ∃ (d : ℕ) (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (E : Matrix δ δ L)
        (X : Matrix ((Fin m ⊕ γ) ⊕ Fin d) δ L) (Y : Matrix δ ((Fin n ⊕ γ) ⊕ Fin d) L),
        E * E = E ∧ X * E = X ∧ E * Y = Y ∧
        fromBlocks ((fromBlocks A B C U).map i) 0 0 (1 : Mat L d d) = X * Y ∧
        ρ.rank ((E.map f).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm)
          ≤ (Fintype.card γ : ℝ) + d)

end B0194.Statements

namespace B0194.Statements

open scoped InnerProductSpace InnerProduct

universe u v

def AffiliatedOperators : Prop :=
  ∀ (G : Type u) [Group G] (ι : Type v) [Fintype ι],
    ∃ (N : Subring (L2 (ι × G) →L[ℂ] L2 (ι × G))) (U : Type (max u v))
      (_ : Ring U) (_ : StarRing U) (j : N →+* U),
      (∀ T, T ∈ N ↔ ∀ (g : G) (x y : L2 (ι × G)),
        (∀ i h, (y : ι × G → ℂ) (i, h) = (x : ι × G → ℂ) (i, h * g)) →
          ∀ i h, (T y : ι × G → ℂ) (i, h) = (T x : ι × G → ℂ) (i, h * g)) ∧
      Function.Injective j ∧
      (∀ A : N, ∃ B : N, B.val = A.val† ∧ j B = star (j A)) ∧
      (∀ A : N, IsUnit (j A) ↔ Function.Injective A.val) ∧
      (∀ x : U, ∃ S A : N, Function.Injective S.val ∧ j S * x = j A) ∧
      (∀ x : U, x * star x = 0 → x = 0) ∧ (∀ x : U, ∃ y : U, x * y * x = x)

end B0194.Statements

namespace B0194

universe u v w

namespace Statements

def RegularMatrices : Prop :=
  ∀ (R : Type u) [Ring R], (∀ a : R, ∃ b : R, a * b * a = a) →
    ∀ m n (A : Mat R m n), ∃ B : Mat R n m, A * B * A = A

def MoorePenroseInverses : Prop :=
  ∀ (R : Type u) [Ring R] [StarRing R], (∀ a : R, ∃ b : R, a * b * a = a) →
    (∀ (n : ℕ) (x : Fin n → R), ∑ i, x i * star (x i) = 0 → ∀ i, x i = 0) →
    ∀ m n (A : Mat R m n), ∃! B, IsMoorePenroseInverse A B

def AffiliatedMatrixRanks : Prop :=
  ∀ (G : Type u) [Group G], ∃ (U : Type u) (_ : Ring U) (_ : StarRing U)
    (φ : MonoidAlgebra ℂ G →+* U) (ρ : SylvesterRank U),
    IsAffiliatedRing G φ ∧ Function.Injective φ ∧
    (∀ m n (A : Mat U m n), ρ.rank A = 0 → A = 0) ∧
    (∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), ρ.rank (A.map φ) = vnRank A) ∧
    (∀ m n (A : Mat U m n), ∃! B, IsMoorePenroseInverse A B) ∧
    (∀ n (A : Mat U n n), IsUnit A ↔ ρ.rank A = n) ∧
    (IntegralRanks G ↔ ∀ x : divisionClosure φ.range, x ≠ 0 → IsUnit x)

def LocallyFiniteLocalization : Prop :=
  ∀ (G : Type u) [Group G], ∃ (U : Type u) (_ : Ring U) (_ : StarRing U)
    (φ : MonoidAlgebra ℂ G →+* U), IsAffiliatedRing G φ ∧ Function.Injective φ ∧
    ∀ k : Subfield ℂ, IsConjugationStable k →
      let f := φ.comp (MonoidAlgebra.mapRingHom G k.subtype)
      let F := ∀ S : Finset G, ∃ H : Subgroup G, (∀ g ∈ S, g ∈ H) ∧ Finite H
      (F → starRegularClosure f.range = f.range) ∧
      (F ↔ IsMatrixLocalization.{u,u,u,v} f (RingHom.id _))

def DirectSumLocalization : Prop :=
  ∀ (I : Type u) (A : Type v) [AddCommGroup A] [Finite A],
    let G := Multiplicative (I →₀ A)
    ∃ (U : Type (max u v)) (_ : Ring U) (_ : StarRing U)
      (φ : MonoidAlgebra ℂ G →+* U), IsAffiliatedRing G φ ∧ Function.Injective φ ∧
      starRegularClosure φ.range = φ.range ∧
      IsMatrixLocalization.{max u v,max u v,max u v,w} φ (RingHom.id _)

end Statements

end B0194

namespace B0194.Statements

universe u

def StarRegularMatrixClosure : Prop :=
  ∀ (R : Type u) [Ring R] [StarRing R], (∀ a : R, ∃ b : R, a * b * a = a) →
    (∀ (n : ℕ) (x : Fin n → R), ∑ i, x i * star (x i) = 0 → ∀ i, x i = 0) →
    ∀ T : Subring R, let S := starRegularClosure T
      (∀ x ∈ S, star x ∈ S) ∧ divisionClosure T ≤ S ∧
      (∀ m n (A : Mat R m n), (∀ i j, A i j ∈ S) →
        ∃ B, IsMoorePenroseInverse A B ∧ ∀ i j, B i j ∈ S) ∧
      ∀ n (A B : Mat R n n), (∀ i j, A i j ∈ S) → A * B = 1 → B * A = 1 →
        ∀ i j, B i j ∈ S

def IntegralStarRegularClosure : Prop :=
  ∀ (G : Type u) [Group G], ∃ (U : Type u) (_ : Ring U) (_ : StarRing U)
    (φ : MonoidAlgebra ℂ G →+* U), IsAffiliatedRing G φ ∧ Function.Injective φ ∧
    ∀ k : Subfield ℂ, IsConjugationStable k →
      let f := φ.comp (MonoidAlgebra.mapRingHom G k.subtype)
      let S := starRegularClosure f.range
      let F := ∀ m n (A : Mat (MonoidAlgebra k G) m n), ∃ z : ℤ, tau k A = z
      (F ↔ ∀ x : S, x ≠ 0 → IsUnit x) ∧ (F → S = divisionClosure f.range)

def StarRegularRankGroup : Prop :=
  ∀ (R : Type u) [Ring R] [StarRing R], (∀ a : R, ∃ b : R, a * b * a = a) →
    (∀ (n : ℕ) (x : Fin n → R), ∑ i, x i * star (x i) = 0 → ∀ i, x i = 0) →
    ∀ (ρ : SylvesterRank R) (L : AddSubgroup ℝ) (T : Subring R),
    (∀ x ∈ T, star x ∈ T) →
    (∀ m n (A : Mat R m n), (∀ i j, A i j ∈ T) → ρ.rank A ∈ L) →
    ∀ m n (A : Mat R m n), (∀ i j, A i j ∈ starRegularClosure T) → ρ.rank A ∈ L

def DiscreteRegularRing : Prop :=
  ∀ (R : Type u) [Ring R], (∀ a : R, ∃ b : R, a * b * a = a) →
    ∀ (ρ : SylvesterRank R) (d : ℕ), 0 < d →
    (∀ a : R, ρ.rank (Matrix.of fun (_ _ : Fin 1) => a) = 0 → a = 0) →
    (∀ a : R, ∃ z : ℤ, (d : ℝ) * ρ.rank (Matrix.of fun (_ _ : Fin 1) => a) = z) →
    ∀ I : Submodule R R, ∃ J : Submodule R R, IsCompl I J

def SemisimpleClassT : Prop :=
  ∀ (G : Type u) [Group G], ClassT G → ∀ d : ℕ, IsLcmFiniteSubgroupOrders G d →
    ∃ (U : Type u) (_ : Ring U) (_ : StarRing U)
      (φ : MonoidAlgebra ℂ G →+* U) (ρ : SylvesterRank U),
      IsAffiliatedRing G φ ∧ Function.Injective φ ∧
      (∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), ρ.rank (A.map φ) = vnRank A) ∧
      ∀ k : Subfield ℂ, IsConjugationStable k →
        let S := starRegularClosure (φ.comp (MonoidAlgebra.mapRingHom G k.subtype)).range
        (∀ I : Submodule S S, ∃ J : Submodule S S, IsCompl I J) ∧
        ∀ m n (A : Mat U m n), (∀ i j, A i j ∈ S) → ∃ z : ℤ, (d : ℝ) * ρ.rank A = z

end B0194.Statements

namespace B0194.Statements

open Filter Topology

universe u v w z

def SeparableEdgeImages : Prop :=
  ∀ (G L : Type u) [Group G] [Group L] (T : TreeAction G) (f : G →* L),
    (∀ x : T.V, Function.Injective (f.comp (T.stab x).subtype)) →
    (IsTorsionFree L → IsTorsionFree G) ∧
    ((∀ e : T.Edge, IsSeparableSubgroup ((T.edgeStab e).map f)) → ∀ d : ℕ, 0 < d →
      (∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ L) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z) →
      ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z)

def TreeMinimum : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G) (ρ κ ε : Type v)
    [Fintype ρ] [Fintype κ] [Fintype ε] (row : ρ → T.V) (loc : κ → T.V)
    (edge : ε → T.V × T.V) (M : L2 ((κ ⊕ ε) × G) →L[ℂ] L2 (ρ × G)),
    T.IsIncidenceOperator row loc edge M →
    let r := TreeAction.traceDimension M.range
    let cost := fun (D : Submodule ℂ (L2 ((κ ⊕ ε) × G))) (Y : Submodule ℂ (L2 (ρ × G))) =>
      (Fintype.card (κ ⊕ ε) : ℝ) - TreeAction.traceDimension D + TreeAction.traceDimension Y
    ∃ D Y, T.IsAdmissiblePair row edge M D Y ∧ r = cost D Y ∧
      ∀ D' Y', T.IsAdmissiblePair row edge M D' Y' →
        r ≤ cost D' Y' ∧ (r = cost D' Y' → D ≤ D' ∧ Y ≤ Y')

def HughesFreeDivisionRanks : Prop :=
  ∀ (G : Type u) (E : Type v) (D : Type w) [Group G] [DivisionRing E] [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D), LocallyIndicable G → IsHughesFree E G D φ →
    (IsMaximalRank (fun m n (A : Mat (MonoidAlgebra E G) m n) => (rowRank (A.map φ) : ℝ)) ∧
      ∀ p : SylvesterRank (MonoidAlgebra E G),
        (∀ n (B : Mat (MonoidAlgebra E G) n n), IsUnit (B.map φ) → p.rank B = n) →
        ∀ m n (A : Mat (MonoidAlgebra E G) m n), p.rank A = rowRank (A.map φ)) ∧
    (∃ (L : Type (max u v)) (_ : Ring L) (i : MonoidAlgebra E G →+* L) (f : L →+* D),
      IsMatrixLocalization.{max u v, w, max u v, z} φ i ∧ f.comp i = φ ∧
        Function.Surjective f ∧ (∃! _ : SylvesterRank L, True) ∧ DivisionRankFactorization f) ∧
    ∀ (F : Type z) [DivisionRing F] (m n : ℕ) [NeZero m] [NeZero n]
      (f : D →+* Mat F m m) (g : D →+* Mat F n n) (d : MonoidAlgebra E G →+ Mat F m n),
      (∀ x y, d (x * y) = f (φ x) * d y + d x * g (φ y)) →
      ∃! e : D →+ Mat F m n, (∀ x y, e (x * y) = f x * e y + e x * g y) ∧
        ∀ r, e (φ r) = d r

end B0194.Statements
