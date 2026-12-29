module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Filter Topology Classical

abbrev Table (A B : Type) := A × B → ℝ

def IsLaw {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1

def prob {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (s : Ω → Prop) : ℝ :=
  ∑ i ∈ univ.filter s, μ i

def law {Ω S : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) (x : S) : ℝ :=
  prob μ (fun i => f i = x)

def entropy {Ω S : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) : ℝ :=
  ∑ x ∈ univ.image f, negMulLog (law μ f x)

def mutualInfo {Ω S T : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) : ℝ :=
  entropy μ f + entropy μ g - entropy μ (fun i => (f i, g i))

def condMutualInfo {Ω S T U : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T)
    (u : Ω → U) : ℝ :=
  entropy μ (fun i => (f i, u i)) + entropy μ (fun i => (g i, u i)) - entropy μ u -
    entropy μ (fun i => (f i, g i, u i))

def supportCard {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → ℕ) : ℕ :=
  ((univ.filter fun i => 0 < μ i).image f).card

def condLaw {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (s : Ω → Prop) (i : Ω) : ℝ :=
  if s i then μ i / prob μ s else 0

structure Extension {A B : Type} (P : Table A B) where
  Ω : Type
  [fintype : Fintype Ω]
  μ : Ω → ℝ
  isLaw : IsLaw μ
  X : Ω → A
  Y : Ω → B
  C : Ω → ℕ
  D : Ω → ℕ
  marginal : law μ (fun i => (X i, Y i)) = P

attribute [instance] Extension.fintype

variable {A B : Type}

def Extension.costE {P : Table A B} (r : Extension P) : ℝ :=
  condMutualInfo r.μ r.X r.Y r.C + condMutualInfo r.μ r.C r.X r.Y +
    condMutualInfo r.μ r.C r.Y r.X

def Extension.costT {P : Table A B} (r : Extension P) : ℝ :=
  condMutualInfo r.μ r.X r.Y r.C + condMutualInfo r.μ r.X r.Y r.D + mutualInfo r.μ r.C r.D

def Extension.ingletonDeficit {P : Table A B} (r : Extension P) : ℝ :=
  mutualInfo r.μ r.X r.Y - r.costT

def Extension.cardC {P : Table A B} (r : Extension P) : ℕ := supportCard r.μ r.C

def Extension.cardD {P : Table A B} (r : Extension P) : ℕ := supportCard r.μ r.D

def Extension.condInfoAt {P : Table A B} (r : Extension P) (z : A × B) : ℝ :=
  mutualInfo (condLaw r.μ (fun i => (r.X i, r.Y i) = z)) r.C r.D

def E (P : Table A B) : ℝ := sInf (Set.range fun r : Extension P => r.costE)

def T (P : Table A B) : ℝ := sInf (Set.range fun r : Extension P => r.costT)

def power (P : Table A B) (n : ℕ) : Table (Fin n → A) (Fin n → B) :=
  fun z => ∏ i, P (z.1 i, z.2 i)

def rate (P : Table A B) (n : ℕ) : ℝ := T (power P n) / (n : ℝ)

def Tinf (P : Table A B) : ℝ := ⨅ n : ℕ, rate P (n + 1)

def tensor {U V : Type} (P : Table A B) (Q : Table U V) : Table (A × U) (B × V) :=
  fun z => P (z.1.1, z.2.1) * Q (z.1.2, z.2.2)

def transpose (P : Table A B) : Table B A := fun z => P (z.2, z.1)

section Finite

variable [Fintype A] [Fintype B]

def hX (P : Table A B) : ℝ := entropy P Prod.fst

def hY (P : Table A B) : ℝ := entropy P Prod.snd

def M (P : Table A B) : ℝ := mutualInfo P Prod.fst Prod.snd

def minInfo (P : Table A B) : ℝ := min (M P) (min (hX P - M P) (hY P - M P))

def deficitRate (P : Table A B) (m : ℕ) : ℝ := M P - rate P m

def deficitLimit (P : Table A B) : ℝ := M P - Tinf P

def cellCount (_ : Table A B) : ℕ := Fintype.card (A × B)

def RealizesTriple (x y z : ℝ) (p : ∀ i j : ℕ, Table (Fin i) (Fin j) → Prop) : Prop :=
  ∃ (i j : ℕ) (P : Table (Fin i) (Fin j)), IsLaw P ∧
    hX P = x ∧ hY P = y ∧ M P = z ∧ p i j P

def RealizesRay (x y z : ℝ) (p : ∀ i j : ℕ, Table (Fin i) (Fin j) → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ RealizesTriple (c * x) (c * y) (c * z) p

def ratioRegion (u v : ℝ) : Prop :=
  0 < u ∧ u < 1 ∧ max u (1 - u) ≤ v ∧ v ≤ 1 ∧
    ∃ (i j : ℕ) (P : Table (Fin i) (Fin j)), IsLaw P ∧ 0 < hX P + hY P ∧
      hX P / (hX P + hY P) = u ∧ entropy P id / (hX P + hY P) = v ∧ E P = M P

def Adjacent (P : Table A B) (z w : A × B) : Prop :=
  0 < P z ∧ 0 < P w ∧ (z.1 = w.1 ∨ z.2 = w.2)

def component (P : Table A B) (z : A × B) : Finset (A × B) :=
  univ.filter fun w => 0 < P w ∧ Relation.ReflTransGen (Adjacent P) z w

def components (P : Table A B) : Finset (Finset (A × B)) :=
  (univ.filter fun z => 0 < P z).image (component P)

def componentWeight (P : Table A B) (j : Finset (A × B)) : ℝ := prob P (· ∈ j)

def componentLaw (P : Table A B) (j : Finset (A × B)) : Table A B := condLaw P (· ∈ j)

def EachComponent (P : Table A B) (p : Table A B → Prop) : Prop :=
  ∀ j ∈ components P, p (componentLaw P j)

def componentEntropy (P : Table A B) : ℝ := entropy P (component P)

def ConnectedSupport (P : Table A B) : Prop := (components P).card = 1

def productDefect (Q : Table A B) : ℝ :=
  ∑ z, (Q z - law Q Prod.fst z.1 * law Q Prod.snd z.2) ^ 2

def UniformUncertaintyGap (P : Table A B) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ r : Extension (power P n),
    (n : ℝ) * (M P - E P + δ) ≤ r.costT

def NoFourCycle (P : Table A B) : Prop :=
  ∀ x x' : A, ∀ y y' : B, x ≠ x' → y ≠ y' →
    ¬ (0 < P (x, y) ∧ 0 < P (x, y') ∧ 0 < P (x', y) ∧ 0 < P (x', y'))

def StarCriterion (P : Table A B) : Prop :=
  ∃ (x : A) (y : B), 0 < P (x, y) ∧ (∀ z, 0 < P z → z.1 = x ∨ z.2 = y) ∧
    √(prob P (fun z => z.2 ≠ y)) + √(prob P (fun z => z.1 ≠ x)) ≤ 1

end Finite

def entropyModulus (d : ℕ) (t : ℝ) : ℝ :=
  if d ≤ 1 then 0 else
    binEntropy (min t (1 - 1 / (d : ℝ))) + min t (1 - 1 / (d : ℝ)) * log ((d : ℝ) - 1)

def roundFactor (d : ℕ) (η τ : ℝ) : ℝ :=
  (1 + 3 * log (d : ℝ) / η) +
    (1 + (1 + 3 * log (d : ℝ) / η)) * log (((1 + ⌈(d : ℝ) / τ⌉₊) ^ d : ℕ) : ℝ) / η

def erasure (ε : ℝ) : Table Bool Bool
  | (false, false) => ε
  | (true, true) => 0
  | _ => (1 - ε) / 2

def odds (ε : ℝ) : ℝ := (1 - ε) / (2 * ε)

def logScale (ε : ℝ) : ℝ := log (1 / ε)

def OddsAtLeastSixteen (ε : ℝ) : Prop := 0 < ε ∧ ε < 1 ∧ 16 ≤ odds ε

def ScaleAtLeastSixtyFour (ε : ℝ) : Prop := 0 < ε ∧ ε < 1 ∧ 64 ≤ logScale ε

def erasureDeficit (ε : ℝ) (m : ℕ) : ℝ := deficitRate (erasure ε) m

def erasureDeficitLimit (ε : ℝ) : ℝ := deficitLimit (erasure ε)

def AdmissibleCap (k : ℕ) : Prop := k = 0 ∨ 2 ≤ k

def WithinCap (k n : ℕ) : Prop := k = 0 ∨ n ≤ k

def capMin (k : ℕ) (u : ℝ) : ℝ := if k = 0 then u else min (k : ℝ) u

def cappedDeficit (ε : ℝ) (h k : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ r : Extension (erasure ε), WithinCap h r.cardC ∧ WithinCap k r.cardD ∧
    r.ingletonDeficit = v}

def CapRetains (ε θ : ℝ) (k : ℕ) : Prop :=
  2 ≤ k ∧ θ * erasureDeficit ε 1 ≤ cappedDeficit ε k k

section Diagonal

variable [Fintype A]

def offDiagonal (P : Table A A) : Finset (A × A) :=
  univ.filter fun z => z.1 ≠ z.2 ∧ 0 < P z

def offDiagonalDegree (P : Table A A) (i : A) : ℕ :=
  ((offDiagonal P).filter fun z => z.1 = i ∨ z.2 = i).card

def incidentMass (P : Table A A) (i : A) : ℝ :=
  P (i, i) + ∑ z ∈ (offDiagonal P).filter (fun z => z.1 = i ∨ z.2 = i), P z

def incidentCells (P : Table A A) (i : A) : Finset (A × A) :=
  (offDiagonal P).filter fun z => z.1 = i ∨ z.2 = i

end Diagonal

structure PositionLists (m : ℕ) where
  Ω : Type
  [fintype : Fintype Ω]
  μ : Ω → ℝ
  isLaw : IsLaw μ
  S : Ω → Fin m
  A : Ω → ℕ
  B : Ω → ℕ
  left : ℕ → Finset (Fin m)
  right : ℕ → Finset (Fin m)
  uniform : ∀ i, law μ S i = 1 / (m : ℝ)
  unique : ∀ i, 0 < μ i → left (A i) ∩ right (B i) = {S i}

attribute [instance] PositionLists.fintype

def PositionLists.deficit {m : ℕ} (g : PositionLists m) : ℝ :=
  log (m : ℝ) - mutualInfo g.μ g.S g.A - mutualInfo g.μ g.S g.B - mutualInfo g.μ g.A g.B

abbrev Bits (m : ℕ) := Fin m → Bool

def flipAt {m : ℕ} (u : Bits m) (i : Fin m) : Bits m :=
  fun j => if i = j then !(u j) else u j

def parityData {m : ℕ} (u : Bits m) (a : ℕ) (s : Finset (Fin m)) : ℕ × Bits m × ℕ :=
  (a, (fun i => if i ∈ s then false else u i), (s.filter fun i => u i = true).card % 2)

def parityWeight {m : ℕ} (g : PositionLists m) (directed : Bool) (z : g.Ω × Bits m) : ℝ :=
  if directed = true then
    if z.2 (g.S z.1) = true then 0 else 2 * g.μ z.1 / (2 : ℝ) ^ m
  else g.μ z.1 / (2 : ℝ) ^ m

def parityDeficit {m : ℕ} (g : PositionLists m) (directed : Bool) : ℝ :=
  let μ := parityWeight g directed
  let U := fun z : g.Ω × Bits m => z.2
  let W := fun z : g.Ω × Bits m => flipAt z.2 (g.S z.1)
  let C := fun z : g.Ω × Bits m => parityData z.2 (g.A z.1) (g.left (g.A z.1))
  let D := fun z : g.Ω × Bits m => parityData z.2 (g.B z.1) (g.right (g.B z.1))
  mutualInfo μ U W - condMutualInfo μ U W C - condMutualInfo μ U W D - mutualInfo μ C D

def atMostOneErasure (ε : ℝ) (m : ℕ) : Table (Bits m) (Bits m) :=
  condLaw (power (erasure ε) m)
    (fun z => (univ.filter fun i => z.1 i = false ∧ z.2 i = false).card ≤ 1)

def oneErasureProb (ε : ℝ) (m : ℕ) : ℝ := (m : ℝ) * ε * (1 - ε) ^ (m - 1)

def errorShare (ε : ℝ) (m : ℕ) : ℝ := (m : ℝ) / (2 * odds ε + m)

def lengthProfile (ε : ℝ) (m : ℕ) : ℝ := min (logScale ε) (log (m : ℝ))

def Retains (ε θ : ℝ) (m : ℕ) : Prop := 0 < m ∧ θ * erasureDeficitLimit ε ≤ erasureDeficit ε m

def leastLength (ε θ : ℝ) : ℕ := sInf {m : ℕ | Retains ε θ m}

def normalizedGap (ε : ℝ) (m : ℕ) : ℝ :=
  (E (erasure ε) - erasureDeficit ε m) / (ε * logScale ε)

def normalizedGapLimit (ε : ℝ) : ℝ :=
  (E (erasure ε) - erasureDeficitLimit ε) / (ε * logScale ε)

abbrev Point := Fin 3 → ℝ

def ingletonTriples (P : Table A B) : Set Point :=
  Set.range fun r : Extension P =>
    ![condMutualInfo r.μ r.X r.Y r.C, condMutualInfo r.μ r.X r.Y r.D, mutualInfo r.μ r.C r.D]

def ingletonRegion (P : Table A B) : Set Point := closure (ingletonTriples P)

def stabilizedRegion (P : Table A B) : Set Point :=
  closure (⋃ n : ℕ, (fun v : Point => ((n : ℝ) + 1)⁻¹ • v) '' ingletonRegion (power P (n + 1)))

def lowerEnvelope (R : Set Point) (u : ℝ × ℝ) : ℝ := sInf {z : ℝ | ![u.1, u.2, z] ∈ R}

def square (t : ℝ) : Set (ℝ × ℝ) := Set.Icc (0 : ℝ × ℝ) (t, t)

def convexEnvelope (R : Set Point) (t : ℝ) (u : ℝ × ℝ) : ℝ :=
  sSup {z : ℝ | ∃ f : ℝ × ℝ → ℝ, ConvexOn ℝ (square t) f ∧
    (∀ v ∈ square t, f v ≤ lowerEnvelope R v) ∧ f u = z}

def RegionsSeparate [Fintype A] [Fintype B] (P : Table A B) : Prop :=
  ∃ v ∈ stabilizedRegion P, v ∉ closure (convexHull ℝ (ingletonRegion P)) ∧
    v 0 + v 1 + v 2 < T P ∧
    (∃ n : ℕ, v ∈ (fun w : Point => ((n : ℝ) + 1)⁻¹ • w) '' ingletonTriples (power P (n + 1))) ∧
    (v 0, v 1) ∈ square (M P) ∧ lowerEnvelope (stabilizedRegion P) (v 0, v 1) ≤ v 2 ∧
    v 2 < convexEnvelope (ingletonRegion P) (M P) (v 0, v 1)

namespace Ratios

variable [Fintype A] [Fintype B]

def Hypercontractive (P : Table A B) : Prop :=
  ∀ (f : A → ℝ) (g : B → ℝ), (∀ i, 0 ≤ f i) → (∀ j, 0 ≤ g j) →
    ∑ i, f i ^ (3 / 2 : ℝ) = (Fintype.card A : ℝ) →
    ∑ j, g j ^ (3 / 2 : ℝ) = (Fintype.card B : ℝ) →
      ∑ z, P z * (f z.1 * g z.2) ≤ 1

def complexForm (S : A → B → ℝ) (f : A → ℂ) (g : B → ℂ) :=
  ∑ i, ∑ j, (S i j : ℂ) * f i * g j

def SpectralBound (S : A → B → ℝ) (s : ℝ) :=
  ∀ (f : A → ℂ) (g : B → ℂ),
    ‖complexForm S f g‖ ^ 2 ≤ s * (∑ i, ‖f i‖ ^ 2) * (∑ j, ‖g j‖ ^ 2)

def centered (D : A → A → ℝ) (d : ℝ) (i j : A) := D i j - d / Fintype.card A

def regularLaw (D : A → A → ℝ) (d : ℝ) : Table A A :=
  fun z => D z.1 z.2 / (Fintype.card A * d)

end Ratios

namespace Statements

open Ratios

def OptimalAuxiliary : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (M P < hX P → E P < hX P - M P) ∧ (M P < hY P → E P < hY P - M P) ∧
    (∃ r : Extension P, r.costE = E P ∧
      r.cardC ≤ (univ.filter fun z => 0 < P z).card + 1) ∧
    E P = ∑ j ∈ components P, componentWeight P j * E (componentLaw P j) ∧
    M P = componentEntropy P + ∑ j ∈ components P, componentWeight P j * M (componentLaw P j) ∧
    T P = componentEntropy P + ∑ j ∈ components P, componentWeight P j * T (componentLaw P j) ∧
    ∀ r : Extension P, r.costE = E P → ∀ i, 0 < r.μ i → ∀ z ∈ component P (r.X i, r.Y i),
      ∃ k, 0 < r.μ k ∧ r.C k = r.C i ∧ (r.X k, r.Y k) = z

def ProductsAndStabilization : Prop :=
  (∀ {A B U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
     (P : Table A B) (Q : Table U V), IsLaw P → IsLaw Q →
       E (tensor P Q) = E P + E Q ∧ T (tensor P Q) ≤ T P + T Q) ∧
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    Tendsto (rate P) atTop (𝓝 (Tinf P)) ∧
    IsLUB (Set.range fun n : ℕ => deficitRate P (n + 1)) (deficitLimit P) ∧
    M P ≤ E P + Tinf P ∧ Tinf P ≤ T P ∧
    ∀ n : ℕ, 0 < n → (n : ℝ) * (M P - E P) ≤ T (power P n)

def UncertaintyIdentity : Prop :=
  ∀ {Ω A B U : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype U]
    (μ : Ω → ℝ), IsLaw μ → ∀ (X : Ω → A) (Y : Ω → B) (W : Ω → U) (C D : Ω → ℕ),
    condMutualInfo μ W (fun i => (C i, D i)) (fun i => (X i, Y i)) = 0 →
    condMutualInfo μ X Y (fun i => (W i, C i)) + condMutualInfo μ X Y (fun i => (W i, D i)) +
      condMutualInfo μ C D W + condMutualInfo μ W (fun i => (X i, Y i)) (fun i => (C i, D i)) +
      condMutualInfo μ W C X + condMutualInfo μ W C Y + condMutualInfo μ W D X +
      condMutualInfo μ W D Y =
      (condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X) +
      (condMutualInfo μ X Y C + condMutualInfo μ X Y D + mutualInfo μ C D) - mutualInfo μ X Y

def ComponentOptimality : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    ∀ r : Extension P, r.costE = E P →
      let J := fun i => component P (r.X i, r.Y i)
      entropy r.μ (fun i => (J i, r.C i)) = entropy r.μ r.C ∧
        ∀ j ∈ components P,
          let ν := condLaw r.μ (fun i => J i = j)
          condMutualInfo ν r.X r.Y r.C + condMutualInfo ν r.C r.X r.Y +
            condMutualInfo ν r.C r.Y r.X = E (componentLaw P j)

/-- R0476 Optimal auxiliaries and support components for entanglement and the Ingleton region: use
  natural logarithms. For a finite pair (X, Y) of law P put M = I(X;Y). Over finite auxiliaries
  jointly distributed with the pair let E and T be the infima of a = I(X;Y|W) + I(W;X|Y) + I(W;Y|X)
  and b = I(X;Y|C) + I(X;Y|D) + I(C;D), respectively. Put T_∞ = inf_{n ≥ 1} T(P^n)/n for independent
  copies. For every P, E is strictly below each positive conditional entropy H(X|Y), H(Y|X) and is
  attained with |supp W| ≤ |supp P| + 1. Let J index the connected component of (X, Y) in the
  bipartite support graph. For j ∈ supp J put w_j = Pr(J = j) and let P_j be the law given J = j.
  Then E = Σ_j w_j E(P_j), M = H(J) + Σ_j w_j M(P_j), T = H(J) + Σ_j w_j T(P_j), every optimal W
  determines J, is optimal given each j ∈ supp J and has supp(W | X, Y) constant within each
  component, and for each j ∈ supp J, E + T_∞ − M ≥ w_j(E(P_j) + T_∞(P_j) − M(P_j)). On independent
  products E is additive and T subadditive. T(P^n)/n → T_∞ ≤ T, M − T_∞ = sup_{n ≥ 1}(M − T(P^n)/n)
  ≤ E and T(P^n) ≥ n(M − E) for n ≥ 1. If W and (C, D) are conditionally independent given (X, Y), a
  + b − M = I(X;Y|W,C) + I(X;Y|W,D) + I(C;D|W) + I(W;X,Y|C,D) + I(W;C|X) + I(W;C|Y) + I(W;D|X) +
  I(W;D|Y) -/
def ComponentBounds : Prop :=
  OptimalAuxiliary ∧ ProductsAndStabilization ∧ UncertaintyIdentity ∧ ComponentOptimality ∧
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    ∀ j ∈ components P, M P - E P + componentWeight P j *
      (Tinf (componentLaw P j) + E (componentLaw P j) - M (componentLaw P j)) ≤ Tinf P

def EntropyRatios : Prop :=
  (∀ x y z t : ℝ,
    ((∃ c : ℝ, 0 < c ∧ RealizesTriple (c * x) (c * y) (c * z) (fun _ _ P => E P = c * t)) ↔
      0 ≤ t ∧ t ≤ z ∧ z ≤ min x y ∧ (t = 0 ∨ t < min x y - z))) ∧
  (∀ x y z t : ℝ, 0 ≤ t → t ≤ z → t < min x y - z →
    ∀ c : ℝ, 8 * log 2 / (min x y - z - t) ≤ c →
      RealizesTriple (c * x) (c * y) (c * z) (fun _ _ P => E P = c * t)) ∧
  ∀ s : ℕ, 4 ≤ s → ∀ t : ℝ, 0 ≤ t → t ≤ ((s : ℝ) - 3) * log 2 →
    RealizesTriple (2 * s * log 2) (2 * s * log 2) t (fun _ _ P => E P = t)

def RegularGraphBound : Prop :=
  ∀ {A : Type} [Fintype A] [Nonempty A] (D : A → A → ℝ) (d l : ℝ),
    (∀ i j, D i j = 0 ∨ D i j = 1) → (∀ i, ∑ j, D i j = d) → (∀ j, ∑ i, D i j = d) →
    0 < d → 0 ≤ l → SpectralBound (centered D d) (l ^ 2) →
    8 * Fintype.card A * l ^ 2 ≤ d ^ 3 →
    Hypercontractive (regularLaw D d) ∧ E (regularLaw D d) = M (regularLaw D d)

def TripleRatios : Prop :=
  (∀ x y z : ℝ, 0 ≤ z → z ≤ min x y →
    (RealizesRay x y z (fun _ _ P => E P = minInfo P) ↔
      (x - z) * (y - z) = 0 ∨ z < min (x - z) (y - z))) ∧
  (∀ x y z : ℝ, 0 < z →
    (RealizesRay x y z (fun _ _ P => E P = M P) ↔ 2 * z < min x y)) ∧
  (∀ u v : ℝ, ratioRegion u v ↔ 0 < u ∧ u < 1 ∧ 1 - min u (1 - u) / 2 < v ∧ v ≤ 1) ∧
  ∀ x y z : ℝ, 0 ≤ z → z ≤ min x y →
    ∀ t : ℝ, 0 ≤ t → t ≤ min z (max 0 (min (x - z) (y - z) - 8 * log 2)) →
      RealizesTriple x y z (fun _ _ P => E P = t)

/-- R0477 Exact entropy ratios with prescribed entanglement: with R0476 notation, for 0 ≤ z ≤ min(x,
  y) a positive multiple of (x, y, z) occurs as (H(X), H(Y), M) with E = min(M, H(X|Y), H(Y|X)) iff
  (x − z)(y − z) = 0 or 2z < min(x, y). For z > 0 such a multiple occurs with E = M iff 2z < min(x,
  y). The region R_ar of (u, v) = (H(X), H(X, Y))/(H(X) + H(Y)) with 0 < u < 1 and E = M is exactly
  0 < u < 1, 1 − min(u, 1 − u)/2 < v ≤ 1. For 0 ≤ z ≤ min(x, y) the triple (x, y, z) itself occurs
  with any prescribed E in [0, min(z, max(0, min(x, y) − z − 8 log 2))]. A positive multiple of (x,
  y, z, t) occurs as (H(X), H(Y), M, E) iff 0 ≤ t ≤ z ≤ min(x, y) and either t = 0 or t < min(x, y)
  − z. For 0 ≤ t ≤ z and t < min(x, y) − z every multiplier c ≥ (8 log 2)/(min(x, y) − z − t) works.
  For integers s ≥ 4, H(X) = H(Y) = 2s log 2 and E = M = t are possible for every 0 ≤ t ≤ (s − 3)
  log 2. A d-regular bipartite graph with N ≥ 1 vertices per side, d > 0 and centered biadjacency
  matrix of operator norm at most λ with 8Nλ² ≤ d³ has a uniform edge law with E = M under which
  conditional expectation is a contraction from L^{3/2}(Y) to L³(X) -/
def ExactRatios : Prop :=
  TripleRatios ∧ EntropyRatios ∧ RegularGraphBound

def SingleCopyEstimate : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    ∀ n : ℕ, 0 < n → ∀ r : Extension (power P n), ∀ η τ : ℝ, 0 < η → 0 < τ →
      ∀ s : ℕ, 0 < s →
        T P ≤ 2 * η + 4 * entropyModulus (cellCount P) τ + 2 * log (cellCount P : ℝ) / s +
          6 * entropyModulus (cellCount P)
            (√((roundFactor (cellCount P) η τ) ^ s * r.costT / (2 * n)))

def FourCycleFreeCriterion : Prop :=
  (∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P → NoFourCycle P →
    (T P = 0 ↔ StarCriterion P) ∧
    (T P = 0 ↔ ∃ r : Extension P, r.cardC ≤ 2 ∧ r.cardD ≤ 2 ∧ r.costT = 0) ∧
    (E P + Tinf P = M P ↔ EachComponent P StarCriterion)) ∧
  (∀ n : ℕ, 3 ≤ n → ∀ P : Table (Fin n) (Fin n), IsLaw P →
    (∀ i j : Fin n, 0 < P (i, j) ↔ j = i ∨ j.val = (i.val + 1) % n) →
      UniformUncertaintyGap P) ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    (E (erasure ε) + T (erasure ε) = M (erasure ε) ↔ 1 / 2 ≤ ε) ∧
    (E (erasure ε) + Tinf (erasure ε) = M (erasure ε) ↔ 1 / 2 ≤ ε) ∧
    (ε < 1 / 2 → 0 < Tinf (erasure ε) ∧ erasureDeficitLimit ε < E (erasure ε))

def EqualityCriterion : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (∀ Q : Table A B, IsLaw Q → |T P - T Q| ≤
      6 * entropyModulus (cellCount P) ((∑ i, |P i - Q i|) / 2)) ∧
    (Tinf P = 0 ↔ T P = 0) ∧
    (E P + T P = M P ↔ E P + Tinf P = M P) ∧
    (E P + Tinf P = M P ↔ EachComponent P (fun Q => T Q = 0)) ∧
    (E P + T P = M P → T P = componentEntropy P ∧ Tinf P = componentEntropy P ∧
      E P = M P - componentEntropy P) ∧
    (UniformUncertaintyGap P ↔ M P < E P + T P) ∧
    (ConnectedSupport P → E P < M P → UniformUncertaintyGap P)

/-- R0478 Single-copy bound for T and equality in the uncertainty inequality: with R0476 notation,
  for every P on A × B with d = |A||B|, n ≥ 1, auxiliaries C, D for P^n of cost b, η, τ > 0 and
  integer s ≥ 1, T(P) ≤ 2η + 4f_d(τ) + (2 log d)/s + 6f_d(√(K^s b/(2n))), where K₁ = 1 + (3 log
  d)/η, K = K₁ + (1 + K₁) log((1 + ⌈d/τ⌉)^d)/η, f₁ = 0 and for d ≥ 2 and t ≥ 0, f_d(t) = h(v) + v
  log(d − 1) with h binary entropy and v = min(t, 1 − 1/d). For any law Q on A × B, |T(P) − T(Q)| ≤
  6f_d(TV(P,Q)). For every P, T_∞ = 0 iff T = 0, and E + T = M iff E + T_∞ = M iff T(P_j) = 0 for
  each j ∈ supp J. In this case T = T_∞ = H(J) and E = M − H(J). Some δ > 0 gives b ≥ n(M − E + δ)
  for all n ≥ 1 and all auxiliaries for P^n iff E + T > M. This gap holds for connected support with
  E < M. For every P with four-cycle-free support graph, T = 0 iff some support edge (x, y) meets
  every support edge and √Pr(X ≠ x) + √Pr(Y ≠ y) ≤ 1, iff binary C, D attain b = 0. For such
  four-cycle-free P, E + T_∞ = M iff E + T = M iff each component law satisfies this edge criterion.
  For any law on {0, …, k − 1}² supported exactly on (i, i), (i, i + 1 mod k), k ≥ 3, this uniform
  gap holds. For the bit law P_ε with masses ε, (1 − ε)/2, (1 − ε)/2, 0 in lexicographic order, 0 <
  ε < 1, E + T = M iff E + T_∞ = M iff ε ≥ 1/2, and ε < 1/2 implies T_∞ > 0 and M − T_∞ < E -/
def BlockBoundAndCriterion : Prop :=
  SingleCopyEstimate ∧ EqualityCriterion ∧ FourCycleFreeCriterion ∧
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P → NoFourCycle P →
    (E P + T P = M P ↔ EachComponent P StarCriterion)

def IncidentDegreeBound : Prop :=
  ∀ {A : Type} [Fintype A] (P : Table A A), IsLaw P → (∀ i, 0 < P (i, i)) →
    ∀ D : ℕ, 1 ≤ D → (∀ i, offDiagonalDegree P i ≤ D) → ∀ r : Extension P,
      ∀ a : A × A → ℝ, (∀ z ∈ offDiagonal P,
        max (incidentMass P z.1) (incidentMass P z.2) ≤ a z * P z) →
      r.ingletonDeficit ≤ (∑ z ∈ offDiagonal P, P z) * (9 + log (D : ℝ)) +
        ∑ z ∈ offDiagonal P, P z * min (r.condInfoAt z) (4 + log (1 + log (a z)))

/-- R0479 Incidence bounds for the Ingleton deficit: with R0476 notation let P be any finite square
  probability table with positive diagonal. Let e range over positive off-diagonal cells, α their
  total mass, d_i their total mass incident to i and m_i = P(i, i) + d_i. For all auxiliaries C, D
  and reals a_e with a_e P(e) ≥ max(m_i, m_j) for e = (i, j), the deficit Δ = M − b satisfies Δ ≤ 9α
  + B + Σ_e P(e) min(I(C;D | (X, Y) = e), 4 + log(1 + log a_e)), with B = α log q for any integer q
  ≥ 1 bounding the number of such cells incident to each i, and with B = Σ_e P(e) log(δ/P(e)) for
  any δ > 0 bounding all d_i. If P(i, i) = d > 0 and d_i ≤ ud for all i with 0 < u ≤ 1, then for all
  L > 0 and all auxiliaries, Δ ≤ α(12 + log u + log L + 2/L) + S + S/L with S = Σ_e P(e)
  log(d/P(e)) -/
def IncidenceBounds : Prop :=
  IncidentDegreeBound ∧
  (∀ {A : Type} [Fintype A] (P : Table A A), IsLaw P →
    ∀ d u L : ℝ, 0 < d → (∀ i, P (i, i) = d) → 0 < u → u ≤ 1 → 0 < L →
    (∀ i, ∑ e ∈ incidentCells P i, P e ≤ u * d) → ∀ r : Extension P,
      let S := ∑ e ∈ offDiagonal P, P e * log (d / P e)
      r.ingletonDeficit ≤ (∑ e ∈ offDiagonal P, P e) *
        (12 + log u + log L + 2 / L) + S + S / L) ∧
  ∀ {A : Type} [Fintype A] (P : Table A A), IsLaw P → (∀ i, 0 < P (i, i)) →
    ∀ δ : ℝ, 0 < δ → (∀ i, ∑ e ∈ incidentCells P i, P e ≤ δ) → ∀ r : Extension P,
      ∀ a : A × A → ℝ, (∀ z ∈ offDiagonal P,
        max (incidentMass P z.1) (incidentMass P z.2) ≤ a z * P z) →
      r.ingletonDeficit ≤ (∑ e ∈ offDiagonal P, P e) * 9 +
        (∑ e ∈ offDiagonal P, P e * log (δ / P e)) +
        ∑ e ∈ offDiagonal P, P e * min (r.condInfoAt e) (4 + log (1 + log (a e)))

/-- R0480 Auxiliary alphabet growth for the three-cell bit law: for P_ε of R0478, 0 < ε < 1, put a =
  (1 − ε)/(2ε), L = log(1/ε), V₁ = M − T, J = I(C;D | (X, Y) = (0, 0)). For all auxiliaries, Δ/ε ≤
  min(9 + J, 13 + log(1 + L)) with Δ as in R0479. Let V(h, k) be the supremum of Δ with support
  sizes |C| ≤ h, |D| ≤ k, allowing integer caps ≥ 2 or ∞. Then V(∞, ∞) = V₁. For a ≥ 16, |V(h, k)/ε
  − log min(h, k, log a)| ≤ 14 and |V₁/ε − log L| ≤ 15. For a ≥ 16 and any real B, Δ ≥ V₁ − Bε
  implies log L − 24 − B ≤ J ≤ log min(|C|, |D|) and min(|C|, |D|) ≥ e^{−24−B} L. For a ≥ 16 some C,
  D have |C|, |D| ≤ log a and Δ ≥ V₁ − 28ε. For each integer k ≥ 2 and all sufficiently small ε > 0,
  in particular whenever L > e^{24}k, max(V(k, ∞), V(∞, k)) < V₁. For 0 < θ < 1 the least integer k
  ≥ 2 with V(k, k) ≥ θV₁ exists and, when a ≥ 16 and L^{1−θ} ≥ 4e^{29}, satisfies e^{−24} L^θ ≤ k ≤
  ⌈e^{29} L^θ⌉ -/
def AlphabetGrowth : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 → cappedDeficit ε 0 0 = erasureDeficit ε 1 ∧
    ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ k : ℕ, IsLeast {j | CapRetains ε θ j} k) ∧
  (∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 → exp 24 * k < logScale ε →
    cappedDeficit ε k 0 < erasureDeficit ε 1 ∧ cappedDeficit ε 0 k < erasureDeficit ε 1) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ r : Extension (erasure ε),
    r.ingletonDeficit / ε ≤ 9 + r.condInfoAt (false, false) ∧
    r.ingletonDeficit / ε ≤ 13 + log (1 + logScale ε)) ∧
  (∀ ε : ℝ, OddsAtLeastSixteen ε →
    (∀ h k : ℕ, AdmissibleCap h → AdmissibleCap k →
      -14 ≤ cappedDeficit ε h k / ε - log (capMin h (capMin k (log (odds ε)))) ∧
      cappedDeficit ε h k / ε - log (capMin h (capMin k (log (odds ε)))) ≤ 14) ∧
    |erasureDeficit ε 1 / ε - log (logScale ε)| ≤ 15 ∧
    (∀ B : ℝ, ∀ r : Extension (erasure ε),
      erasureDeficit ε 1 - B * ε ≤ r.ingletonDeficit →
        log (logScale ε) - 24 - B ≤ r.condInfoAt (false, false) ∧
        r.condInfoAt (false, false) ≤ log (min r.cardC r.cardD : ℝ) ∧
        exp (-24 - B) * logScale ε ≤ (min r.cardC r.cardD : ℝ)) ∧
    ∃ r : Extension (erasure ε), (r.cardC : ℝ) ≤ log (odds ε) ∧
      (r.cardD : ℝ) ≤ log (odds ε) ∧ erasureDeficit ε 1 - 28 * ε ≤ r.ingletonDeficit) ∧
  (∀ k : ℕ, 2 ≤ k → ∀ᶠ ε : ℝ in 𝓝[>] 0,
    cappedDeficit ε k 0 < erasureDeficit ε 1 ∧ cappedDeficit ε 0 k < erasureDeficit ε 1) ∧
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ ε : ℝ, OddsAtLeastSixteen ε →
    4 * exp 29 ≤ logScale ε ^ (1 - θ) →
      ∃ k : ℕ, IsLeast {j | CapRetains ε θ j} k ∧
        exp (-24) * logScale ε ^ θ ≤ (k : ℝ) ∧ k ≤ ⌈exp 29 * logScale ε ^ θ⌉₊

/-- R0481 Ingleton deficits from palette parity laws: for any palette parity law of R0374 with d = m
  ≥ 1 and uniform Z, put F = log m − I(Z;X) − I(Z;Y) − I(X;Y). The original weights and those
  conditioned on U_Z = 0 are probability laws with deficits F and at least F − 4 log 2,
  respectively. For P_ε of R0478, 0 < ε < 1, put p = mε(1 − ε)^{m−1}. Then m M(P_ε) − T(P_ε^m) ≥ p(F
  − 4 log 2) − 2h(p), with h binary entropy, and some auxiliaries for P_ε^m give deficit at least
  p(F − 4 log 2) − 2h(p). Under P_ε^m conditioned on at most one (0, 0), some finite auxiliaries
  give deficit at least m(F − 1 − 4 log 2)/((1 − ε)/ε + m). For all integers s, b ≥ 1 with m ≤ b^s
  there is such a palette parity law with F ≥ 2 log m − s log b − 3 log(sb² + 1) − 4s log 2. For
  every m ≥ 1 there is such a palette parity law with F ≥ log m − 17 − 14√(log(2m)) -/
def PositionListBounds : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ g : PositionLists m,
      IsLaw (parityWeight g false) ∧ IsLaw (parityWeight g true) ∧
      parityDeficit g false = g.deficit ∧ g.deficit - 4 * log 2 ≤ parityDeficit g true ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        oneErasureProb ε m * (g.deficit - 4 * log 2) - 2 * binEntropy (oneErasureProb ε m) ≤
          (m : ℝ) * erasureDeficit ε m ∧
        (∃ r : Extension (power (erasure ε) m),
          oneErasureProb ε m * (g.deficit - 4 * log 2) - 2 * binEntropy (oneErasureProb ε m) ≤
            r.ingletonDeficit) ∧
        (∃ r : Extension (atMostOneErasure ε m),
            errorShare ε m * (g.deficit - (1 + 4 * log 2)) ≤ r.ingletonDeficit)) ∧
    (∀ s b : ℕ, 0 < s → 0 < b → m ≤ b ^ s → ∃ g : PositionLists m,
      log (m : ℝ) - ((s : ℝ) * log b - log m + 3 * log ((s : ℝ) * b ^ 2 + 1) +
        4 * (s : ℝ) * log 2) ≤ g.deficit) ∧
    ∃ g : PositionLists m, log (m : ℝ) - (17 + 14 * √(log (2 * (m : ℝ)))) ≤ g.deficit

def FiniteCounterexample : Prop :=
  let n : ℕ := 2 ^ 400
  let ε : ℝ := 1 / (400 * (n : ℝ))
  100 * ε < erasureDeficit ε n ∧ erasureDeficit ε 1 < 20 * ε ∧
    T (power (erasure ε) n) < (n : ℝ) * T (erasure ε) ∧
    ∃ j : ℕ, j < 400 ∧
      T (power (power (erasure ε) (2 ^ j)) 2) < 2 * T (power (erasure ε) (2 ^ j))

def RegionSeparation : Prop :=
  (∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    Tinf P < T P → RegionsSeparate P) ∧
  RegionsSeparate (erasure (1 / (400 * (2 : ℝ) ^ 400))) ∧
  ∀ᶠ ε : ℝ in 𝓝[>] 0, RegionsSeparate (erasure ε)

/-- R0482 Strict subadditivity of T and separation of Ingleton regions: for P_ε of R0478 with n =
  2^400 and ε = 1/(400n), M − T(P_ε^n)/n > 100ε, M − T(P_ε) < 20ε, T(P_ε^n) < nT(P_ε) and T(Q²) <
  2T(Q) for Q = P_ε^{2^j} with some integer 0 ≤ j < 400. With R0476 notation let R(P) be the closure
  of the triples (I(X;Y|C), I(X;Y|D), I(C;D)) and R_∞(P) the closure of the union of R(P^m)/m over m
  ≥ 1. For every P, T_∞ < T iff for some m ≥ 1 an actual triple for P^m divided by m has sum below
  T. In this case such a point can be chosen in R_∞ outside the closed convex hull of R. Its first
  two coordinates lie in [0, M]², where its third lies at or above the lower envelope of R_∞ and
  strictly below the lower convex envelope of the lower envelope of R on that square. Such a point
  exists for the specified P_ε and for all sufficiently small ε > 0. For 0 < ε < 1 with log(1/ε) ≥
  10000, T_∞ < T and such a point exists -/
def StrictSubadditivity : Prop :=
  FiniteCounterexample ∧ RegionSeparation ∧
  (∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (Tinf P < T P ↔ ∃ m : ℕ, 0 < m ∧ ∃ r : Extension (power P m), r.costT / m < T P)) ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 → 10000 ≤ logScale ε →
    Tinf (erasure ε) < T (erasure ε) ∧ RegionsSeparate (erasure ε)

def LengthProfile : Prop :=
  (∀ ε : ℝ, ScaleAtLeastSixtyFour ε → ∀ m : ℕ, 0 < m → (m : ℝ) * ε ≤ 1 / logScale ε ^ 2 →
    max (log (logScale ε) - 15) (log (m : ℝ) - 30 * (1 + √(log (2 * (m : ℝ))))) ≤
      erasureDeficit ε m / ε ∧
    erasureDeficit ε m / ε ≤ log (m : ℝ) + log (logScale ε) + 16) ∧
  (∀ m : ℕ, 0 < m → ∀ᶠ ε : ℝ in 𝓝[>] 0,
    |rate (erasure ε) m - (M (erasure ε) - ε * log (logScale ε))| ≤ ε * (16 + log (m : ℝ))) ∧
  (∀ ε : ℝ, ScaleAtLeastSixtyFour ε →
    logScale ε - 49 * √(logScale ε) ≤ erasureDeficitLimit ε / ε ∧
    erasureDeficitLimit ε / ε ≤ logScale ε + 1 ∧
    |Tinf (erasure ε) - (M (erasure ε) - ε * logScale ε)| ≤ 49 * ε * √(logScale ε)) ∧
  (∀ k : ℕ, ∀ θ : ℝ, 0 < θ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ m : ℕ, 0 < m → m ≤ k →
    erasureDeficit ε m < θ * erasureDeficitLimit ε ∧ Tinf (erasure ε) < rate (erasure ε) m) ∧
  (∀ ε : ℝ, ScaleAtLeastSixtyFour ε → ∀ m : ℕ, 0 < m →
    |erasureDeficit ε m / ε - lengthProfile ε m| ≤ 49 * √(logScale ε)) ∧
  Tendsto (fun ε : ℝ => ⨆ j : ℕ, |erasureDeficit ε (j + 1) / (ε * logScale ε) -
    min 1 (log ((j : ℝ) + 1) / logScale ε)|) (𝓝[>] 0) (𝓝 0) ∧
  ∀ θ : ℝ, 0 < θ → θ < 1 →
    (∀ ε : ℝ, 0 < ε → ε < 1 → IsLeast {m : ℕ | Retains ε θ m} (leastLength ε θ)) ∧
    (∀ ε : ℝ, ScaleAtLeastSixtyFour ε → 50 ≤ (1 - θ) * √(logScale ε) →
      |log (leastLength ε θ : ℝ) - θ * logScale ε| ≤ 98 * √(logScale ε)) ∧
    Tendsto (fun ε : ℝ => log (leastLength ε θ : ℝ) / logScale ε) (𝓝[>] 0) (𝓝 θ)

def UncertaintyGapProfile : Prop :=
  (∀ ε : ℝ, ScaleAtLeastSixtyFour ε →
    0 < normalizedGapLimit ε ∧ normalizedGapLimit ε ≤ 50 / √(logScale ε) ∧
    ∀ m : ℕ, 0 < m →
      |normalizedGap ε m - max 0 (1 - log (m : ℝ) / logScale ε)| ≤ 98 / √(logScale ε)) ∧
  Tendsto normalizedGapLimit (𝓝[>] 0) (𝓝 0) ∧
  (∀ m : ℕ, 0 < m → Tendsto (fun ε => normalizedGap ε m) (𝓝[>] 0) (𝓝 1)) ∧
  Tendsto (fun ε => erasureDeficitLimit ε / E (erasure ε)) (𝓝[>] 0) (𝓝 1)

/-- R0483 Block lengths and uncertainty gaps for the three-cell bit law: for P_ε of R0478, 0 < ε <
  1, set L = log(1/ε), V_m = M − T(P_ε^m)/m, V_∞ = M − T_∞ and G_j = (E − V_j)/(εL) for j = m, ∞ and
  integer m ≥ 1. For every m ≥ 1, 0 ≤ V₁ ≤ V_m ≤ V_∞ ≤ E ≤ H(X|Y) ≤ h(ε) ≤ ε(L + 1) with h binary
  entropy. For integers m, k ≥ 1, ⌊m/k⌋ k V_k ≤ m V_m. For L ≥ 64 and m ≥ 1 with mε ≤ L^{−2},
  max(log L − 15, log m − 30(1 + √(log(2m)))) ≤ V_m/ε ≤ log m + log L + 16. For each m ≥ 1 and all
  sufficiently small ε > 0, |V_m − ε log L| ≤ ε(16 + log m). For L ≥ 64, L − 49√L ≤ V_∞/ε ≤ L + 1,
  |V_∞ − εL| ≤ 49ε√L and |E/ε − L| ≤ 49√L. For every integer k ≥ 0 and θ > 0, all sufficiently small
  ε > 0 give V_m < θV_∞ and T_∞ < T(P_ε^m)/m for 1 ≤ m ≤ k. For k ≥ 1 it suffices that min(θ, 1)√L >
  log k + 100. For L ≥ 64 and all m ≥ 1, |V_m/ε − min(L, log m)| ≤ 49√L. For L ≥ 64, sup_{m ≥ 1}
  |V_m/(εL) − min(1, (log m)/L)| ≤ 49/√L, and this supremum tends to zero as ε → 0+. For 0 < θ < 1
  the least m ≥ 1 with V_m ≥ θV_∞ exists, satisfies |log m − θL| ≤ 98√L when L ≥ 64 and (1 − θ)√L ≥
  50, and (log m)/L → θ as ε → 0+. For ε < 1/2, G_∞ > 0. For L ≥ 64, 0 < G_∞ ≤ 50/√L and |G_m −
  max(0, 1 − (log m)/L)| ≤ 98/√L for all m ≥ 1. As ε → 0+, E/(εL) → 1, G_∞ → 0, G_m → 1 for each
  fixed m ≥ 1 and V_∞/E → 1 -/
def BlockProfile : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ m k : ℕ, 0 < m → 0 < k →
    ((m / k : ℕ) : ℝ) * k * erasureDeficit ε k ≤ m * erasureDeficit ε m) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → 0 < normalizedGapLimit ε) ∧
  (∀ ε : ℝ, ScaleAtLeastSixtyFour ε →
    |E (erasure ε) / ε - logScale ε| ≤ 49 * √(logScale ε) ∧
    (⨆ j : ℕ, |erasureDeficit ε (j + 1) / (ε * logScale ε) -
      min 1 (log ((j : ℝ) + 1) / logScale ε)|) ≤ 49 / √(logScale ε)) ∧
  Tendsto (fun ε => E (erasure ε) / (ε * logScale ε)) (𝓝[>] 0) (𝓝 1) ∧
  (∀ k : ℕ, 0 < k → ∀ θ : ℝ, 0 < θ → ∀ ε : ℝ, 0 < ε → ε < 1 →
    log k + 100 < min θ 1 * √(logScale ε) → ∀ m : ℕ, 0 < m → m ≤ k →
    erasureDeficit ε m < θ * erasureDeficitLimit ε ∧ Tinf (erasure ε) < rate (erasure ε) m) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ m : ℕ, 0 < m →
    0 ≤ erasureDeficit ε 1 ∧ erasureDeficit ε 1 ≤ erasureDeficit ε m ∧
    erasureDeficit ε m ≤ erasureDeficitLimit ε ∧ erasureDeficitLimit ε ≤ E (erasure ε) ∧
    E (erasure ε) ≤ entropy (erasure ε) id - hY (erasure ε) ∧
    entropy (erasure ε) id - hY (erasure ε) ≤ binEntropy ε ∧
    binEntropy ε ≤ ε * (logScale ε + 1)) ∧ LengthProfile ∧ UncertaintyGapProfile

end Statements

end B0184
