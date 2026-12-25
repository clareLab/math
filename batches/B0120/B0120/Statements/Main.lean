module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

namespace B0120

open Module

noncomputable def ncRank {K X Y ι : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (M : ι → X →ₗ[K] Y) : ℕ :=
  ⨅ U : Submodule K X, (finrank K X - finrank K U + finrank K ↥(⨆ i, U.map (M i)))

def heisenbergMul {F : Type*} [CommRing F] (g h : F × F × F) : F × F × F :=
  (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + h.2.2 + g.2.1 * h.1)

def heisenbergInv {F : Type*} [CommRing F] (g : F × F × F) : F × F × F :=
  (-g.1, -g.2.1, -g.2.2 + g.2.1 * g.1)

def convolutionMatrix {F K : Type*} [CommRing F] [CommRing K] {b : ℕ}
    (f : F × F × F → Matrix (Fin b) (Fin b) K) :
    Matrix ((F × F × F) × Fin b) ((F × F × F) × Fin b) K :=
  fun p p' => f (heisenbergMul (heisenbergInv p.1) p'.1) p.2 p'.2

def heisenbergSum {F K : Type*} [CommRing F] [DecidableEq F] [CommRing K] {b : ℕ}
    (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K) (g : F × F × F) :
    Matrix (Fin b) (Fin b) K :=
  (if g.1 = 0 ∧ g.2.1 = 0 then Matrix.diagonal fun i => if g.2.2 = c i then 1 else 0 else 0) +
    (if g.2.1 = 0 ∧ g.2.2 = 0 then A g.1 else 0) + (if g.1 = 0 ∧ g.2.2 = 0 then B g.2.1 else 0)

namespace Statements

/-- R0286 Rank uncertainty for incoherent random coefficients: let M_1, …, M_m be complex l × k
  matrices with noncommutative rank ν and S = Σ_i rk M_i, let η be a real number, μ ≥ 0 and
  d_1, …, d_m complex random variables on a probability space with |d_i| ≤ 1,
  E|d_i|² ≥ 1 − η for every i and |E d_i conj(d_j)| ≤ μ for all i ≠ j; then
  E rk(Σ_i d_i M_i) ≥ (1 − η)ν²/S − μν (where 0/0 = 0) -/
def RankUncertaintyIncoherent : Prop :=
  ∀ (k l m : ℕ) (M : Fin m → Matrix (Fin l) (Fin k) ℂ) (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] (d : Fin m → Ω → ℂ)
    (η μ : ℝ), 0 ≤ μ → (∀ i, Measurable (d i)) → (∀ i ω, ‖d i ω‖ ≤ 1) →
    (∀ i, 1 - η ≤ ∫ ω, ‖d i ω‖ ^ 2 ∂P) →
    (∀ i j, i ≠ j → ‖∫ ω, d i ω * star (d j ω) ∂P‖ ≤ μ) →
    (1 - η) * (ncRank (fun i => (M i).mulVecLin) : ℝ) ^ 2 / (∑ i, ((M i).rank : ℝ)) -
        μ * ncRank (fun i => (M i).mulVecLin) ≤
      ∫ ω, ((∑ i, d i ω • M i).rank : ℝ) ∂P

def RankUncertaintyCharactersBound : Prop :=
  ∀ (K X Y G ι : Type) [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] [Group G] [Fintype G] [Fintype ι]
    (χ : ι → G →* Kˣ), Function.Injective χ → ∀ M : ι → X →ₗ[K] Y,
    Fintype.card G * ncRank M ^ 2 ≤
      (∑ i, finrank K ↥(LinearMap.range (M i))) *
        ∑ t, finrank K ↥(LinearMap.range (∑ i, ((χ i t : Kˣ) : K) • M i))

def RankUncertaintyCharactersSharp : Prop :=
  ∀ (K : Type) [Field K] (m r : ℕ) (ζ : K), 0 < m → IsPrimitiveRoot ζ m →
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (χ : Fin m → G →* Kˣ),
      Fintype.card G = m ∧ Function.Injective χ ∧
      ∀ M : Fin m → (Fin r → K) →ₗ[K] Fin r → K, (∀ i, M i = LinearMap.id) →
        ncRank M = r ∧ Fintype.card G * ncRank M ^ 2 =
          (∑ i, finrank K ↥(LinearMap.range (M i))) *
            ∑ t, finrank K ↥(LinearMap.range (∑ i, ((χ i t : Kˣ) : K) • M i))

/-- R0287 Rank uncertainty for distinct characters over any field: (1) for every field K, finite
  group G, pairwise distinct homomorphisms χ_i : G → Kˣ (i ∈ ι, ι finite) and linear maps
  M_i : X → Y between finite-dimensional vector spaces over K with noncommutative rank ν,
  |G| ν² ≤ (Σ_i rk M_i) · Σ_{t ∈ G} rk(Σ_i χ_i(t) M_i); (2) if K contains a primitive m-th root
  of unity, then for every r there are a group G of order m and pairwise distinct homomorphisms
  χ_1, …, χ_m : G → Kˣ such that M_i = id on Kʳ (i ≤ m) has ν = r and equality in (1) -/
def RankUncertaintyCharacters : Prop :=
  RankUncertaintyCharactersBound ∧ RankUncertaintyCharactersSharp

/-- R0288 Rank bound for Gauss circulants: let F be a finite field with q elements, K a field
  with exactly q − 1 multiplicative characters F → K, ψ : F → K a nontrivial additive character,
  G(χ) = Σ_{x ∈ Fˣ} χ(x)ψ(x) the Gauss sum, and M_γ : X → Y (γ running over the multiplicative
  characters) linear maps between finite-dimensional vector spaces over K with noncommutative
  rank ν; then (q − 1)² ν² ≤ q (Σ_γ rk M_γ) Σ_t rk(Σ_γ G(tγ) M_γ), t running over the
  multiplicative characters -/
def GaussCirculantRankBound : Prop :=
  ∀ (F K X Y : Type) [Field F] [Fintype F] [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [Fintype (MulChar F K)] (ψ : AddChar F K), ψ ≠ 1 →
    Fintype.card (MulChar F K) = Fintype.card F - 1 → ∀ M : MulChar F K → X →ₗ[K] Y,
    ((Fintype.card F : ℝ) - 1) ^ 2 * (ncRank M : ℝ) ^ 2 ≤
      (Fintype.card F : ℝ) * (∑ γ, (finrank K ↥(LinearMap.range (M γ)) : ℝ)) *
        ∑ t, (finrank K ↥(LinearMap.range (∑ γ, gaussSum (t * γ) ψ • M γ)) : ℝ)

def OrbitIntersectionBound : Prop :=
  ∀ (K V G : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G]
    [Fintype G] (ρ : Representation K G V) (A H : Submodule K V) (δ : ℝ),
    (∀ P : Submodule K V, (∀ g, P.map (ρ g) ≤ P) →
      (finrank K ↥(A ⊓ P) : ℝ) + finrank K ↥(H ⊓ P) - finrank K P ≤ δ) →
    (∑ g, (finrank K ↥(A.map (ρ g) ⊓ H) : ℝ)) / Fintype.card G ≤
      finrank K A - (finrank K A : ℝ) ^ 2 / finrank K V + δ

def OrbitIntersectionDisjoint : Prop :=
  ∀ (K V G : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G]
    [Fintype G] (ρ : Representation K G V) (A H : Submodule K V),
    (∃ g, A.map (ρ g) ⊓ H = ⊥) →
    (∑ g, (finrank K ↥(A.map (ρ g) ⊓ H) : ℝ)) / Fintype.card G ≤
      finrank K A - (finrank K A : ℝ) ^ 2 / finrank K V

def OrbitIntersectionSemistable : Prop :=
  ∀ (K V G : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G]
    [Fintype G] (ρ : Representation K G V) (A H : Submodule K V) (s : ℝ),
    (∀ P : Submodule K V, (∀ g, P.map (ρ g) ≤ P) →
      (finrank K ↥(A ⊓ P) : ℝ) ≤ s * finrank K P) →
    (∑ g, (finrank K ↥(A.map (ρ g) ⊓ H) : ℝ)) / Fintype.card G ≤ s * finrank K H

/-- R0289 Orbit intersections for finite group actions over any field: let a finite group G act
  linearly on a finite-dimensional vector space V over a field and let A, H be subspaces of V;
  (1) if δ is a real number with dim(A ∩ P) + dim(H ∩ P) − dim P ≤ δ for every G-invariant
  subspace P, then (1/|G|) Σ_{g ∈ G} dim(gA ∩ H) ≤ dim A − (dim A)²/dim V + δ (where 0/0 = 0);
  (2) if gA ∩ H = 0 for some g ∈ G, then (1/|G|) Σ_{g ∈ G} dim(gA ∩ H) ≤ dim A − (dim A)²/dim V;
  (3) if s is a real number with dim(A ∩ P) ≤ s dim P for every G-invariant subspace P, then
  (1/|G|) Σ_{g ∈ G} dim(gA ∩ H) ≤ s dim H -/
def OrbitIntersection : Prop :=
  OrbitIntersectionBound ∧ OrbitIntersectionDisjoint ∧ OrbitIntersectionSemistable

def HeisenbergDiagonalShift : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (b : ℕ) (c : Fin b → F)
    (A B : F → Matrix (Fin b) (Fin b) ℂ), (∀ i, c i ≠ 0) →
    Fintype.card F ^ 3 * b ≤ 2 * (convolutionMatrix (heisenbergSum c A B)).rank

def HeisenbergDiagonalShiftSharp : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : F), ringChar F = 2 → c ≠ 0 →
    2 * (convolutionMatrix (heisenbergSum (fun _ : Fin 1 => c)
      (fun x => if x = 0 then -1 else (0 : Matrix (Fin 1) (Fin 1) ℂ)) 0)).rank =
      Fintype.card F ^ 3

/-- R0290 Rank of Heisenberg convolutions with diagonal central shifts: let F be a finite field
  with q elements and H = F³ the Heisenberg group with product
  (r, s, t)(x, y, z) = (r + x, s + y, t + z + sx); for c_1, …, c_b ∈ F \ {0} and complex b × b
  matrices a_x, b_y (x, y ∈ F) let f = Σ_i δ_(0,0,c_i) ⊗ E_ii + Σ_x δ_(x,0,0) ⊗ a_x
  + Σ_y δ_(0,y,0) ⊗ b_y : H → M_b(ℂ) and T_f the q³b × q³b convolution matrix with blocks
  f(h⁻¹h') (h, h' ∈ H); (1) rk T_f ≥ q³b/2; (2) if q is even and c ∈ F \ {0}, then
  f = δ_(0,0,c) − δ_e (b = 1) has rk T_f = q³/2 -/
def HeisenbergDiagonalShiftRank : Prop :=
  HeisenbergDiagonalShift ∧ HeisenbergDiagonalShiftSharp

/-- R0291 Rank of Heisenberg convolutions with a common central shift: let F be a finite field of
  characteristic 2 with q elements, H = F³ the Heisenberg group with product
  (r, s, t)(x, y, z) = (r + x, s + y, t + z + sx), K a field of characteristic ≠ 2, c ∈ F \ {0},
  a_x, b_y (x, y ∈ F) b × b matrices over K, f = δ_(0,0,c) ⊗ I_b + Σ_x δ_(x,0,0) ⊗ a_x
  + Σ_y δ_(0,y,0) ⊗ b_y : H → M_b(K) and T_f the q³b × q³b convolution matrix with blocks
  f(h⁻¹h') (h, h' ∈ H); then 3 rk T_f ≥ q³b, 56 rk T_f ≥ 19q³b if q = 4, and
  (3q − 1) rk T_f ≥ q⁴b if q ≥ 8 -/
def HeisenbergCommonShift : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] (b : ℕ) (c : F)
    (A B : F → Matrix (Fin b) (Fin b) K), ringChar F = 2 → ringChar K ≠ 2 → c ≠ 0 →
    Fintype.card F ^ 3 * b ≤ 3 * (convolutionMatrix (heisenbergSum (fun _ => c) A B)).rank ∧
    (Fintype.card F = 4 →
      19 * Fintype.card F ^ 3 * b ≤
        56 * (convolutionMatrix (heisenbergSum (fun _ => c) A B)).rank) ∧
    (8 ≤ Fintype.card F → Fintype.card F ^ 4 * b ≤
      (3 * Fintype.card F - 1) * (convolutionMatrix (heisenbergSum (fun _ => c) A B)).rank)

end Statements

end B0120
