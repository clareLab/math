module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace B0114

open Matrix Module MeasureTheory ProbabilityTheory

@[ext] structure SignVertex {R S : Type*} (D : R → S → ℤˣ) where
  r : R
  s : S
  a : ℤˣ
  b : ℤˣ
  mul_eq : a * b = D r s

instance {R S : Type*} [DecidableEq R] [DecidableEq S] (D : R → S → ℤˣ) :
    DecidableEq (SignVertex D) :=
  fun v w => decidable_of_iff (v.r = w.r ∧ v.s = w.s ∧ v.a = w.a ∧ v.b = w.b)
    SignVertex.ext_iff.symm

noncomputable instance {R S : Type*} [Fintype R] [Fintype S] (D : R → S → ℤˣ) :
    Fintype (SignVertex D) :=
  Fintype.ofInjective (fun v : SignVertex D => (v.r, v.s, v.a, v.b)) fun v w h => by
    simp only [Prod.mk.injEq] at h
    exact SignVertex.ext h.1 h.2.1 h.2.2.1 h.2.2.2

def SignVertex.Conflict {R S : Type*} {D : R → S → ℤˣ} (v w : SignVertex D) : Prop :=
  (v.r = w.r ∧ v.a ≠ w.a) ∨ (v.s = w.s ∧ v.b ≠ w.b)

def conflictGraph {R S : Type*} (D : R → S → ℤˣ) : SimpleGraph (SignVertex D) where
  Adj v w := v.Conflict w
  symm := ⟨fun _ _ h => by
    rcases h with h | h
    exacts [Or.inl ⟨h.1.symm, Ne.symm h.2⟩, Or.inr ⟨h.1.symm, Ne.symm h.2⟩]⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact h.2 rfl⟩

def innerProductSign (h : ℕ) (r s : Fin h → ZMod 2) : ℤˣ := (-1) ^ (r ⬝ᵥ s).val

noncomputable def minrank {V : Type*} [Fintype V] (G : SimpleGraph V) (F : Type*) [Field F] :
    ℕ :=
  sInf {n | ∃ M : Matrix V V F, (∀ v, M v v ≠ 0) ∧
    (∀ u v, u ≠ v → ¬ G.Adj u v → M u v = 0) ∧ M.rank = n}

def IsRepresentation {V F : Type*} [Field F] (G : SimpleGraph V) (d : ℕ)
    (M : Matrix (V × Fin d) (V × Fin d) F) : Prop :=
  (∀ v i j, M (v, i) (v, j) = if i = j then 1 else 0) ∧
    ∀ u v, u ≠ v → ¬ G.Adj u v → ∀ i j, M (u, i) (v, j) = 0

noncomputable def fractionalHaemers {V : Type*} [Fintype V] (G : SimpleGraph V)
    (F : Type*) [Field F] : ℝ :=
  ⨅ p : (Σ d : ℕ+, {M : Matrix (V × Fin d) (V × Fin d) F // IsRepresentation G d M}),
    (p.2.1.rank : ℝ) / (p.1 : ℝ)

def strongPow {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Fin k → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).imp Eq.symm fun h' => G.adj_symm h'⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def shannonCapacity {V : Type*} (G : SimpleGraph V) : ℝ :=
  ⨆ k : ℕ, ((strongPow G (k + 1)).indepNum : ℝ) ^ ((1 : ℝ) / (k + 1))

noncomputable def lovaszTheta {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup {t | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧ (∀ i j, G.Adj i j → B i j = 0) ∧
    t = ∑ i, ∑ j, B i j}

structure FlagPair (K : Type*) [Field K] (n : ℕ) (J : Finset ℕ) where
  P : ℕ → Submodule K (Fin n → K)
  Q : ℕ → Submodule K (Fin n → K)
  finrank_P : ∀ a ∈ J, finrank K (P a) = a
  finrank_Q : ∀ a ∈ J, finrank K (Q a) = n - a
  isCompl : ∀ a ∈ J, IsCompl (P a) (Q a)
  mono_P : ∀ a ∈ J, ∀ a' ∈ J, a ≤ a' → P a ≤ P a'
  anti_Q : ∀ a ∈ J, ∀ a' ∈ J, a ≤ a' → Q a' ≤ Q a

noncomputable def centeredSumProbability (n : ℕ) (J : Finset ℕ) : ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin n))).real
    {x | ∀ a ∈ J, 0 < ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < a),
      (x l - (∑ i, x i) / n)}


namespace Statements

/-- R0267 Rank of matrices supported on the conflict graph of a sign matrix: for every field F,
  finite sets R and S and D : R × S → {±1}, let G_D be the conflict graph of D, whose vertices are
  the (r, s, a, b) ∈ R × S × {±1} × {±1} with ab = D(r, s), two vertices being adjacent when they
  have the same r and different a or the same s and different b; then for every finite set K, every
  map λ from K to the vertices of G_D and every K × K matrix M over F whose principal submatrix on
  each fibre λ⁻¹(v) is invertible and with M_{kk'} = 0 whenever λ(k) ≠ λ(k') are not adjacent,
  24 rank M ≥ 7|K|; moreover 24 minrank_F(G_D) ≥ 7|V(G_D)| and the fractional Haemers number
  satisfies H_f(G_D; F) ≥ 7|V(G_D)|/24 -/
def SignMatrixConflictRank : Prop :=
  ∀ (F : Type) [Field F] (R S : Type) [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (D : R → S → ℤˣ),
    (∀ (K : Type) [Fintype K] [DecidableEq K] (lab : K → SignVertex D) (M : Matrix K K F),
      (∀ v : SignVertex D, IsUnit (M.submatrix (fun k : {k // lab k = v} => k.1)
        (fun k : {k // lab k = v} => k.1))) →
      (∀ k k', lab k ≠ lab k' → ¬ (lab k).Conflict (lab k') → M k k' = 0) →
      7 * Fintype.card K ≤ 24 * M.rank) ∧
    7 * Fintype.card (SignVertex D) ≤ 24 * minrank (conflictGraph D) F ∧
    7 * (Fintype.card (SignVertex D) : ℝ) / 24 ≤ fractionalHaemers (conflictGraph D) F

/-- R0268 Fractional Haemers number below the Lovász number for complements of inner-product
  conflict graphs: for h ≥ 1 let G_h be the conflict graph (as in R0267) of the sign matrix
  (r, s) ↦ (-1)^{r·s} on F_2^h × F_2^h, H_h its complement and β_h = 1/4 + arcsin(1/(h + 1))/(2π);
  for every field F of characteristic 2 the Shannon capacity, the fractional Haemers number, the
  independence number and the Lovász number satisfy Θ(H_h) ≤ H_f(H_h; F) ≤ 1/β_h,
  H_f(G_h; F) ≥ 2^{2h+1} β_h, α(H_h) = 2 and ϑ(H_h) ≥ 4/(1 + 2^{-h/2}), and H_f(H_h; F) < ϑ(H_h) for
  h ≥ 8 -/
def InnerProductConflictGraph : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ (F : Type) [Field F] [CharP F 2],
    shannonCapacity (conflictGraph (innerProductSign h))ᶜ ≤
        fractionalHaemers (conflictGraph (innerProductSign h))ᶜ F ∧
      fractionalHaemers (conflictGraph (innerProductSign h))ᶜ F ≤
        (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹ ∧
      2 ^ (2 * h + 1) * (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi)) ≤
        fractionalHaemers (conflictGraph (innerProductSign h)) F ∧
      (conflictGraph (innerProductSign h))ᶜ.indepNum = 2 ∧
      4 / (1 + 2 ^ (-(h : ℝ) / 2)) ≤ lovaszTheta (conflictGraph (innerProductSign h))ᶜ ∧
      (8 ≤ h → fractionalHaemers (conflictGraph (innerProductSign h))ᶜ F <
        lovaszTheta (conflictGraph (innerProductSign h))ᶜ)

/-- R0269 Rank of block matrices supported on shared flag subspaces: let K be a field and for c < p
  let n_c ≥ 2 and J_c ⊆ {1, …, n_c - 1}; for i < m and c < p let (P_i^c(a), Q_i^c(a))_{a ∈ J_c} be
  subspaces of K^{n_c} with dim P_i^c(a) = a, dim Q_i^c(a) = n_c - a and
  P_i^c(a) ⊕ Q_i^c(a) = K^{n_c}, P_i^c increasing and Q_i^c decreasing in a; let M = (M_{ij}) be a
  block matrix over K with b_i × b_j blocks, invertible diagonal blocks, and such that for all i < j
  with M_{ij} ≠ 0 there are c and a, a' ∈ J_c with P_j^c(a) = Q_i^c(a'); then rank
  M ≥ (∏_c β_{n_c}(J_c)) Σ_i b_i, where β_n(J) is the probability that Σ_{l ≤ a} (Z_l - Z̄) > 0 for
  all a ∈ J, for independent standard normal Z_1, …, Z_n with mean Z̄; moreover
  β_n({1, …, n - 1}) = 1/n for n ≥ 2, and β_n(J) ≥ (3/4) P(Z_1 > 4 δ^{-3/2}) for 0 < δ < 1/2, n ≥ 2
  and J = {a ∈ {1, …, n - 1} : δn ≤ a ≤ (1 - δ)n} -/
def FlagChainRank : Prop :=
  (∀ (K : Type) [Field K] (m p : ℕ) (n : Fin p → ℕ) (J : Fin p → Finset ℕ),
    (∀ c, 2 ≤ n c ∧ ∀ a ∈ J c, 1 ≤ a ∧ a < n c) →
    ∀ (fl : Fin m → (c : Fin p) → FlagPair K (n c) (J c)) (b : Fin m → ℕ)
      (M : Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) K),
    (∀ i, IsUnit (M.submatrix (Sigma.mk i) (Sigma.mk i))) →
    (∀ i j, i < j → (∃ x y, M ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
      ∃ c, ∃ a ∈ J c, ∃ a' ∈ J c, (fl j c).P a = (fl i c).Q a') →
    (∏ c, centeredSumProbability (n c) (J c)) * (∑ i, (b i : ℝ)) ≤ M.rank) ∧
  (∀ n : ℕ, 2 ≤ n → centeredSumProbability n (Finset.Icc 1 (n - 1)) = 1 / n) ∧
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ n : ℕ, 2 ≤ n →
    3 / 4 * (gaussianReal 0 1).real (Set.Ioi (4 * δ ^ (-(3 : ℝ) / 2))) ≤
      centeredSumProbability n
        ((Finset.Icc 1 (n - 1)).filter fun a => δ * n ≤ a ∧ (a : ℝ) ≤ (1 - δ) * n)

/-- R0270 Average rank of affine matrix families over a finite field: let F be a finite field with q
  elements; for all m, k, k' and k × k' matrices A_0, …, A_m over F, the average of
  rank(A_0 + Σ_t y_t A_t) over y ∈ F^m is at least (1 - 1/q) times the rank of A_0 + Σ_t Y_t A_t
  over the rational function field F(Y_1, …, Y_m); in particular, for every k and every linear
  subspace L of the k × k matrices over F, the average of rank(I + A) over A ∈ L is at least
  (1 - 1/q) k, with equality for L = F · I -/
def AffineAverageRank : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    (∀ (m k k' : ℕ) (A : Fin (m + 1) → Matrix (Fin k) (Fin k') F),
      (1 - 1 / (Fintype.card F : ℝ)) *
          ((A 0).map (algebraMap F (FractionRing (MvPolynomial (Fin m) F))) +
            ∑ t : Fin m, (algebraMap (MvPolynomial (Fin m) F)
              (FractionRing (MvPolynomial (Fin m) F)) (MvPolynomial.X t)) •
                (A t.succ).map (algebraMap F (FractionRing (MvPolynomial (Fin m) F)))).rank ≤
        (∑ y : Fin m → F, ((A 0 + ∑ t, y t • A t.succ).rank : ℝ)) / (Fintype.card F : ℝ) ^ m) ∧
    (∀ (k : ℕ) (L : Submodule F (Matrix (Fin k) (Fin k) F)) [Fintype L],
      (1 - 1 / (Fintype.card F : ℝ)) * k ≤
        (∑ A : L, ((1 + (A : Matrix (Fin k) (Fin k) F)).rank : ℝ)) / Fintype.card L) ∧
    ∀ k : ℕ, (∑ c : F, ((1 + c • (1 : Matrix (Fin k) (Fin k) F)).rank : ℝ)) / Fintype.card F =
      (1 - 1 / (Fintype.card F : ℝ)) * k

end Statements

end B0114
