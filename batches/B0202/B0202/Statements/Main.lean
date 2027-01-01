module

public import B0191.Hyperlinear.ProjectionImprovement

@[expose] public section

namespace B0202.Statements

open B0191 Filter Topology
open scoped InnerProductSpace

def IsGapPair {G : Type} [Group G] (S : Finset G) (κ : ℝ) : Prop :=
  S.Nonempty ∧ 0 < κ ∧
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : SoficGroups.UnitaryRepresentation G H) (ξ : H),
    (∀ y : H, (∀ g, π g y = y) → ⟪y, ξ⟫_ℂ = 0) →
    4 * S.card * κ * ‖ξ‖ ^ 2 ≤ ∑ s ∈ S, ‖π s ξ - ξ‖ ^ 2

def HasImprovement {ι : Type} [Fintype ι] {d : ℕ} (u : ι → UnitaryMatrix d)
    (κ α ε C : ℝ) : Prop :=
  let E := fun x : ComplexMatrix d => Spectral.commutatorEnergy (fun j => (u j).val) x
  ∃ r : ComplexMatrix d, star r = r ∧ r * r = r ∧ ‖matrixVector (1 - r)‖ ^ 2 ≤ ε ∧
    ∀ p : ComplexMatrix d, star p = p → p * p = p → r * p = p →
      ∃ f : ComplexMatrix d, star f = f ∧ f * f = f ∧
        |‖matrixVector f‖ ^ 2 - ‖matrixVector p‖ ^ 2| ≤ ‖matrixVector (f - p)‖ ^ 2 ∧
        κ * ‖matrixVector (f - p)‖ ^ 2 ≤ C * E p ∧ E f ≤ α * ‖matrixVector p‖ ^ 2


/-- R0553 Sharp projection improvement in unitary approximations: call (S,κ) a gap pair of a group G
  if S ⊆ G is finite and nonempty, κ > 0 and ∑_{s∈S} ‖π(s)ξ−ξ‖² ≥ 4|S|κ‖ξ‖² for every unitary
  representation π of G on a complex Hilbert space and every vector ξ orthogonal to the π-invariant
  vectors. Put E_U(X) = ∑_{s∈S} ‖[U(s),X]‖₂²/(4|S|), with normalized trace τ and associated 2-norm.
  For every gap pair (S,κ) and α,ε,η > 0 there are a finite F ⊆ G and δ > 0 such that every map
  U : G → U(d), d ≥ 1, with U(1) = 1 and ‖U(gh)−U(g)U(h)‖₂² ≤ δ for g,h ∈ F admits a projection r
  with τ(1−r) ≤ ε such that every projection p ≤ r admits a projection f with
  |τ(f)−τ(p)| ≤ ‖f−p‖₂², κ‖f−p‖₂² ≤ (2+η)E_U(p) and E_U(f) ≤ ατ(p). The same holds with
  κ = K²/(4|S|) for every Kazhdan pair (Q,K) of G and finite nonempty S ⊇ Q, which lowers the
  constant 9+η of R0513 to 2+η. For every gap pair (S,κ), d ≥ 1 and homomorphism U : G → U(d),
  every projection p ∈ M_d(ℂ) admits a projection f commuting with U(G) with
  |τ(f)−τ(p)| ≤ ‖f−p‖₂² and κ‖f−p‖₂² ≤ 2E_U(p). The constant 2 is optimal: on the group G = {1,s} of
  order two with S = G, ({s},2) is a Kazhdan pair, (S,1/2) is a gap pair and every gap pair (S,κ)
  has κ ≤ 1/2; for the homomorphism U with U(s) = diag(1,−1) and the projection p onto ℂ(1,1),
  E_U(p) = 1/8 and τ(p) = 1/2; for every α > 0 every projection f with E_U(f) ≤ ατ(p) satisfies
  ‖f−p‖₂²/2 ≥ (2−4√α)E_U(p), with equality for some f with E_U(f) = ατ(p) if α ≤ 1/4; every
  projection f commuting with U(s) satisfies ‖f−p‖₂²/2 = 2E_U(p); and for every ε < 1/2, every real
  C such that for every α > 0 some projection r with τ(1−r) ≤ ε lets every projection p' ≤ r admit a
  projection f with |τ(f)−τ(p')| ≤ ‖f−p'‖₂², ‖f−p'‖₂²/2 ≤ C·E_U(p') and E_U(f) ≤ ατ(p') satisfies
  C ≥ 2 -/
def SharpProjectionImprovement : Prop :=
  (∀ (G : Type) [Group G] (S : Finset G) (κ : ℝ), IsGapPair S κ →
    ∀ α ε η : ℝ, 0 < α → 0 < ε → 0 < η →
      ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
        ∀ (d : ℕ), 0 < d → ∀ (U : G → UnitaryMatrix d), U 1 = 1 →
        (∀ g ∈ F, ∀ h ∈ F,
          ‖matrixVector ((U (g * h)).val - (U g).val * (U h).val)‖ ^ 2 ≤ δ) →
        HasImprovement (fun s : S => U s) κ α ε (2 + η)) ∧
  (∀ (G : Type) [Group G] (S : Finset G), S.Nonempty →
    ∀ Q : SoficGroups.KazhdanPair.{0,0} G, Q.generators ⊆ S →
    ∀ α ε η : ℝ, 0 < α → 0 < ε → 0 < η →
      ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
        ∀ (d : ℕ), 0 < d → ∀ (U : G → UnitaryMatrix d), U 1 = 1 →
        (∀ g ∈ F, ∀ h ∈ F,
          ‖matrixVector ((U (g * h)).val - (U g).val * (U h).val)‖ ^ 2 ≤ δ) →
        HasImprovement (fun s : S => U s) (Q.kazhdanConstant ^ 2 / (4 * S.card)) α ε
          (2 + η)) ∧
  (∀ (G : Type) [Group G] (S : Finset G) (κ : ℝ), IsGapPair S κ →
    ∀ (d : ℕ), 0 < d → ∀ (U : G →* UnitaryMatrix d) (p : ComplexMatrix d),
      star p = p → p * p = p →
      ∃ f : ComplexMatrix d, star f = f ∧ f * f = f ∧ (∀ g, (U g).val * f = f * (U g).val) ∧
        |‖matrixVector f‖ ^ 2 - ‖matrixVector p‖ ^ 2| ≤ ‖matrixVector (f - p)‖ ^ 2 ∧
        κ * ‖matrixVector (f - p)‖ ^ 2 ≤
          2 * Spectral.commutatorEnergy (fun s : S => (U s).val) p) ∧
  ∃ (Q : SoficGroups.KazhdanPair.{0,0} (Multiplicative (ZMod 2)))
    (U : Multiplicative (ZMod 2) →* UnitaryMatrix 2),
    Q.generators = {Multiplicative.ofAdd 1} ∧ Q.kazhdanConstant = 2 ∧
    (U (Multiplicative.ofAdd 1)).val = !![1, 0; 0, -1] ∧
    let S : Finset (Multiplicative (ZMod 2)) := Finset.univ
    let E := fun x : ComplexMatrix 2 => Spectral.commutatorEnergy (fun s : S => (U s).val) x
    let p : ComplexMatrix 2 := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
    IsGapPair S (1 / 2) ∧ (∀ κ : ℝ, IsGapPair S κ → κ ≤ 1 / 2) ∧
    star p = p ∧ p * p = p ∧ E p = 1 / 8 ∧ ‖matrixVector p‖ ^ 2 = 1 / 2 ∧
    (∀ α : ℝ, 0 < α → ∀ f : ComplexMatrix 2, star f = f → f * f = f →
      E f ≤ α * ‖matrixVector p‖ ^ 2 →
      (2 - 4 * Real.sqrt α) * E p ≤ 1 / 2 * ‖matrixVector (f - p)‖ ^ 2) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 / 4 → ∃ f : ComplexMatrix 2, star f = f ∧ f * f = f ∧
      E f = α * ‖matrixVector p‖ ^ 2 ∧
      1 / 2 * ‖matrixVector (f - p)‖ ^ 2 = (2 - 4 * Real.sqrt α) * E p) ∧
    (∀ f : ComplexMatrix 2, star f = f → f * f = f →
      (U (Multiplicative.ofAdd 1)).val * f = f * (U (Multiplicative.ofAdd 1)).val →
      1 / 2 * ‖matrixVector (f - p)‖ ^ 2 = 2 * E p) ∧
    ∀ ε C : ℝ, ε < 1 / 2 →
      (∀ α : ℝ, 0 < α → HasImprovement (fun s : S => U s) (1 / 2) α ε C) → 2 ≤ C

/-- R0554 Projection improvement for unitary tuples along an ultrafilter: let ω be an ultrafilter on
  ℕ, h ≥ 1, d_n ≥ 1, u_n ∈ U(d_n)^h, E_n(X) = ∑_j ‖[u_{j,n},X]‖₂²/(4h) with normalized trace τ and
  associated 2-norm, and κ > 0 such that for all X_n ∈ M_{d_n}(ℂ) of operator norm at most 1 and
  every ζ > 0 there are C_n ∈ M_{d_n}(ℂ) with sup_n ‖C_n‖₂ < ∞, ‖[u_{j,n},C_n]‖₂ → 0 along ω for
  each j and ‖X_n−C_n‖₂² ≤ κ⁻¹E_n(X_n)+ζ for ω-almost every n. Then for all α,ε,η > 0, ω-almost
  every n admits a projection r with τ(1−r) ≤ ε such that every projection p ≤ r admits a projection
  f with |τ(f)−τ(p)| ≤ ‖f−p‖₂², κ‖f−p‖₂² ≤ (2+η)E_n(p) and E_n(f) ≤ ατ(p) -/
def TupleImprovement : Prop :=
  ∀ (ω : Ultrafilter ℕ) (h : ℕ), 0 < h → ∀ (d : ℕ → ℕ), (∀ n, 0 < d n) →
    ∀ (u : ∀ n, Fin h → UnitaryMatrix (d n)) (κ : ℝ), 0 < κ →
    (∀ X : ∀ n, ComplexMatrix (d n), (∀ n, Spectral.IsContraction (X n)) → ∀ ζ : ℝ, 0 < ζ →
      ∃ C : ∀ n, ComplexMatrix (d n), (∃ B : ℝ, ∀ n, ‖matrixVector (C n)‖ ≤ B) ∧
        (∀ j, Tendsto (fun n => ‖matrixVector ((u n j).val * C n - C n * (u n j).val)‖)
          (ω : Filter ℕ) (𝓝 0)) ∧
        ∀ᶠ n in (ω : Filter ℕ), ‖matrixVector (X n - C n)‖ ^ 2 ≤
          κ⁻¹ * Spectral.commutatorEnergy (fun j => (u n j).val) (X n) + ζ) →
    ∀ α ε η : ℝ, 0 < α → 0 < ε → 0 < η →
      ∀ᶠ n in (ω : Filter ℕ), HasImprovement (u n) κ α ε (2 + η)

end B0202.Statements
