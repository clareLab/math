module

public import B0096.Statements.Main
public import B0096.SimplicialComplex.Basic
public import Lueck.Definitions.Approximation

@[expose] public section

namespace B0158

open Filter Topology Pointwise B0096

def chainOrbitRel {V : Type} [DecidableEq V] (Γ : Type) [Group Γ] [MulAction Γ V]
    (L : AbstractSimplicialComplex V) (n : ℕ) :
    Setoid {σ : Fin (n + 1) → L.faces // StrictAnti σ} where
  r σ τ := ∃ g : Γ, ∀ i, g • ((σ.1 i : L.faces) : Finset V) = τ.1 i
  iseqv :=
    { refl := fun _ => ⟨1, fun _ => one_smul Γ _⟩
      symm := fun ⟨g, h⟩ => ⟨g⁻¹, fun i => by rw [← h i, inv_smul_smul]⟩
      trans := fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, fun i => by rw [mul_smul, h i, h' i]⟩ }

noncomputable def chainCount {V : Type} [DecidableEq V] (Γ : Type) [Group Γ] [MulAction Γ V]
    (L : AbstractSimplicialComplex V) (n : ℕ) : ℕ :=
  Nat.card (Quotient (chainOrbitRel Γ L n))

namespace Statements

/-- R0385 Quantitative transfer of homology growth from free group actions to compact special
  groups: for r ∈ ℕ let the free group F_r act simplicially on a locally finite simplicial complex
  L, freely on vertices with finitely many vertex orbits. Let A be the right-angled Artin group on
  the 1-skeleton of the barycentric subdivision Sd L, with the induced F_r-action, and c_n the
  number of F_r-orbits of n-simplices of Sd L. All c_n are finite. There is a finite S ⊆ F_r ∖ {1}
  such that for every finite-index normal subgroup Γ′ of F_r the following hold for G = A ⋊ Γ′.
  There is a connected compact nonpositively curved cube complex X with π₁X ≅ G, of dimension d + 2
  if r > 0 and dim L = d ≥ 0, and A-special if Γ′ ∩ S = ∅. For every prime p and every descending
  chain (Λ_j) of finite-index normal subgroups of F_r with trivial intersection there is such a
  chain (G_j) in G with G_j ∩ Γ′ = Λ_j ∩ Γ′ and with p-power indices if all [F_r : Λ_j] are powers
  of p. For every finite-index normal subgroup U of G, every integer N ≥ 0 such that each standard
  generator of A has order at least N in G/U, every field k and every q ≥ 3, N·|dim_k H_q(U;
  k)/[G : U] − dim_k H_{q−1}(Λ \ |L|; k)/[Γ′ : Λ]| ≤ [F_r : Γ′]·((q − 1)c_{q−2} + 2q c_{q−1} + (q +
  1)c_q), where Λ = U ∩ Γ′. For every sequence (U_j) of finite-index normal subgroups of G such that
  for every N, for all large j, each standard generator of A has order at least N in G/U_j, every
  field k and every q ≥ 3, dim_k H_q(U_j; k)/[G : U_j] − dim_k H_{q−1}(Λ_j \ |L|; k)/[Γ′ : Λ_j] → 0,
  where Λ_j = U_j ∩ Γ′. The same holds for every descending chain (U_j) of finite-index normal
  subgroups of G with trivial intersection -/
def HomologyGrowthTransfer : Prop :=
  ∀ (r : ℕ) (V : Type) [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
    (L : AbstractSimplicialComplex V) (hL : IsInvariant (FreeGroup (Fin r)) L),
    (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1) →
    Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V) →
    (∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) →
    (∀ n, Finite (Quotient (chainOrbitRel (FreeGroup (Fin r)) L n))) ∧
    ∃ S : Finset (FreeGroup (Fin r)), 1 ∉ S ∧
      ∀ (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.Normal] [Γ'.FiniteIndex],
        (∃ (X : PrecubicalSet) (v : X.cube 0), X.IsNonpositivelyCurved ∧ X.IsCompact ∧
          X.IsConnected ∧
          (0 < r → ∀ d : ℕ, IsGreatest (Finset.card '' L.faces) (d + 1) →
            X.HasDimension (d + 2)) ∧
          Nonempty ((RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L hL).comp
            Γ'.subtype] Γ') ≃* X.FundamentalGroup v) ∧
          ((∀ s ∈ S, s ∉ Γ') → X.IsSpecial)) ∧
        (∀ p : ℕ, p.Prime → ∀ Λ : ℕ → Subgroup (FreeGroup (Fin r)), IsResidualChain Λ →
          ∃ c : ℕ → Subgroup (RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L
            hL).comp Γ'.subtype] Γ'), IsResidualChain c ∧
            (∀ j, (c j).comap SemidirectProduct.inr = (Λ j).subgroupOf Γ') ∧
            ((∀ j, ∃ e, (Λ j).index = p ^ e) → ∀ j, ∃ e, (c j).index = p ^ e)) ∧
        (∀ (U : Subgroup (RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L hL).comp
            Γ'.subtype] Γ')) [U.Normal] [U.FiniteIndex] (N : ℕ),
          (∀ (s : L.faces) (m : ℕ), 0 < m → m < N →
            SemidirectProduct.inl (PresentedGroup.of s ^ m) ∉ U) →
          ∀ (k : Type) [Field k] (q : ℕ), 3 ≤ q →
            (N : ℝ) * |(groupBetti k U q : ℝ) / U.index -
              (quotientBetti k L ((U.comap SemidirectProduct.inr).map Γ'.subtype) (q - 1) : ℝ) /
                (U.comap SemidirectProduct.inr).index| ≤
              ((Γ'.index * ((q - 1) * chainCount (FreeGroup (Fin r)) L (q - 2) +
                2 * q * chainCount (FreeGroup (Fin r)) L (q - 1) +
                (q + 1) * chainCount (FreeGroup (Fin r)) L q) : ℕ) : ℝ)) ∧
        (∀ (U : ℕ → Subgroup (RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L
            hL).comp Γ'.subtype] Γ')) [∀ j, (U j).Normal] [∀ j, (U j).FiniteIndex],
          (∀ N : ℕ, ∀ᶠ j in atTop, ∀ (s : L.faces) (m : ℕ), 0 < m → m < N →
            SemidirectProduct.inl (PresentedGroup.of s ^ m) ∉ U j) →
          ∀ (k : Type) [Field k] (q : ℕ), 3 ≤ q →
          Tendsto (fun j => (groupBetti k (U j) q : ℝ) / (U j).index -
            (quotientBetti k L (((U j).comap SemidirectProduct.inr).map Γ'.subtype) (q - 1) : ℝ) /
              ((U j).comap SemidirectProduct.inr).index) atTop (𝓝 0)) ∧
        ∀ c : ℕ → Subgroup (RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L
          hL).comp Γ'.subtype] Γ'), IsResidualChain c → ∀ (k : Type) [Field k] (q : ℕ), 3 ≤ q →
          Tendsto (fun j => (groupBetti k (c j) q : ℝ) / (c j).index -
            (quotientBetti k L (((c j).comap SemidirectProduct.inr).map Γ'.subtype) (q - 1) : ℝ) /
              ((c j).comap SemidirectProduct.inr).index) atTop (𝓝 0)

/-- R0386 Matrix nullities over F_p[F_r] and mod p homology growth of compact special groups: for
  every prime p, all r, a, b ∈ ℕ with b ≥ 1 and every a × b matrix M over F_p[F_r], there are a free
  F_r-action on a set V with finitely many orbits, an invariant locally finite simplicial complex L
  of dimension 3 on V, an integer χ and a finite S ⊆ F_r ∖ {1} with the following properties. For
  every finite-index normal subgroup N of F_r, writing n(M, N) = dim_{F_p} ker(M : F_p[F_r/N]^b →
  F_p[F_r/N]^a) and ν(M, N) = n(M, N)/[F_r : N], dim H_3(N \ |L|; F_p) = n(M, N) and dim H_2(N \
  |L|; F_p) = n(M, N) + χ[F_r : N]. For every finite-index normal subgroup Γ′ of F_r, let G = A ⋊ Γ′
  with A as in R0385. If Γ′ ∩ S = ∅, G is the fundamental group of a connected compact nonpositively
  curved A-special cube complex X, with dim X = 5 if r > 0. For all Γ′ as above, including those
  meeting S, and all descending chains (Λ_j) in F_r and (G_j) in G of finite-index normal subgroups
  with trivial intersection such that Λ_j ≤ Γ′ and G_j ∩ Γ′ = Λ_j, dim H_4(G_j; F_p)/[G : G_j] −
  [F_r : Γ′]ν(M, Λ_j) → 0 and dim H_3(G_j; F_p)/[G : G_j] − [F_r : Γ′](ν(M, Λ_j) + χ) → 0 -/
def NullityHomologyGrowth : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r a b : ℕ), 0 < b →
    ∀ M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r))),
    ∃ (V : Type) (_ : DecidableEq V) (_ : MulAction (FreeGroup (Fin r)) V)
      (L : AbstractSimplicialComplex V) (hL : IsInvariant (FreeGroup (Fin r)) L),
      (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1) ∧
      Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V) ∧
      (∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) ∧
      IsGreatest (Finset.card '' L.faces) 4 ∧
      ∃ (χ : ℤ) (S : Finset (FreeGroup (Fin r))), 1 ∉ S ∧
        (∀ (N : Subgroup (FreeGroup (Fin r))) [N.Normal] [N.FiniteIndex],
          quotientBetti (ZMod p) L N 3 = Lueck.nullity M N ∧
          (quotientBetti (ZMod p) L N 2 : ℤ) = Lueck.nullity M N + χ * N.index) ∧
        ∀ (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.Normal] [Γ'.FiniteIndex],
          ((∀ s ∈ S, s ∉ Γ') → ∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧
            X.IsCompact ∧ X.IsConnected ∧ (0 < r → X.HasDimension 5) ∧
            Nonempty ((RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L hL).comp
              Γ'.subtype] Γ') ≃* X.FundamentalGroup v)) ∧
          ∀ (Λ : ℕ → Subgroup (FreeGroup (Fin r))) [∀ j, (Λ j).Normal]
            (c : ℕ → Subgroup (RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L
              hL).comp Γ'.subtype] Γ')), IsResidualChain Λ → IsResidualChain c →
            (∀ j, Λ j ≤ Γ') → (∀ j, (c j).comap SemidirectProduct.inr = (Λ j).subgroupOf Γ') →
            Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index -
              Γ'.index * Lueck.normalizedNullity M (Λ j)) atTop (𝓝 0) ∧
            Tendsto (fun j => (groupBetti (ZMod p) (c j) 3 : ℝ) / (c j).index -
              Γ'.index * (Lueck.normalizedNullity M (Λ j) + χ)) atTop (𝓝 0)

/-- R0387 Mod p homology growth of compact special groups with equal gaps of at least 1 in degrees 4
  and 3, sharpening R0224: for every prime p there are a connected compact nonpositively curved
  A-special cube complex X of dimension 5 with fundamental group G, descending chains (G_j), (G′_j)
  of normal subgroups of G of p-power index with trivial intersection and G′_j ≤ G_j, a real λ ≥ 1
  and an integer μ ≥ 0 such that dim H_4(G_j; F_p)/[G : G_j] → λ, dim H_4(G′_j; F_p)/[G : G′_j] → 0,
  dim H_3(G_j; F_p)/[G : G_j] → μ + λ and dim H_3(G′_j; F_p)/[G : G′_j] → μ -/
def ChainDependenceEqualGaps : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧ X.IsCompact ∧
    X.IsConnected ∧ X.HasDimension 5 ∧ ∃ (G : Type) (_ : Group G),
      Nonempty (G ≃* X.FundamentalGroup v) ∧ ∃ c c' : ℕ → Subgroup G, IsResidualChain c ∧
        IsResidualChain c' ∧ (∀ j, c' j ≤ c j) ∧ (∀ j, ∃ e, (c j).index = p ^ e) ∧
        (∀ j, ∃ e, (c' j).index = p ^ e) ∧ ∃ (l : ℝ) (μ : ℕ), 1 ≤ l ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index) atTop (𝓝 l) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c' j) 4 : ℝ) / (c' j).index) atTop (𝓝 0) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 3 : ℝ) / (c j).index) atTop
            (𝓝 ((μ : ℝ) + l)) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c' j) 3 : ℝ) / (c' j).index) atTop (𝓝 (μ : ℝ))

end Statements

end B0158
