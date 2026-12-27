module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace B0155

open Matrix

def IsEdgeRates {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  w.IsSymm ∧ (∀ i, w i i = 0) ∧ ∀ i j, 0 ≤ w i j

def IsConnectedEdgeRates {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (SimpleGraph.fromRel fun i j => 0 < w i j).Connected

def generator {S : Type} [Fintype S] [DecidableEq S] (q : S → S → ℝ) : Matrix S S ℝ :=
  fun s s' => if s = s' then ∑ r ∈ Finset.univ.erase s, q s r else -q s s'

noncomputable def transitionMatrix {S : Type} [Fintype S] [DecidableEq S] (L : Matrix S S ℝ)
    (t : ℝ) : Matrix S S ℝ :=
  NormedSpace.exp ((-t) • L)

noncomputable def totalVariation {S : Type} [Fintype S] (μ ν : S → ℝ) : ℝ :=
  (∑ s, |μ s - ν s|) / 2

noncomputable def worstCaseDistance {S : Type} [Fintype S] [DecidableEq S] (L : Matrix S S ℝ)
    (t : ℝ) : ℝ :=
  ⨆ s, totalVariation (transitionMatrix L t s) fun _ => 1 / (Fintype.card S : ℝ)

noncomputable def mixingTime {S : Type} [Fintype S] [DecidableEq S] (L : Matrix S S ℝ) (ε : ℝ) :
    ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ worstCaseDistance L t ≤ ε}

def independentWalksRates {n : ℕ} (k : ℕ) (w : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin k → Fin n) : ℝ :=
  ∑ ν, if ∀ μ, μ ≠ ν → x μ = y μ then w (x ν) (y ν) else 0

def interchangeRates {n : ℕ} (k : ℕ) (w : Matrix (Fin n) (Fin n) ℝ) (x y : Fin k ↪ Fin n) : ℝ :=
  ∑ a, ∑ b, if a < b ∧ (y : Fin k → Fin n) = Equiv.swap a b ∘ x ∧ y ≠ x then w a b else 0

def exclusionRates {n : ℕ} (k : ℕ) (w : Matrix (Fin n) (Fin n) ℝ)
    (A B : {A : Finset (Fin n) // A.card = k}) : ℝ :=
  ∑ a, ∑ b, if a < b ∧ B.1 = A.1.map (Equiv.swap a b).toEmbedding ∧ B ≠ A then w a b else 0

noncomputable def spectralGap {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {μ : ℝ | 0 < μ ∧ ∃ f : Fin n → ℝ, f ≠ 0 ∧ generator w *ᵥ f = μ • f}

open Classical in
noncomputable def unitRates {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

def triangularPrism : SimpleGraph (Fin 6) :=
  ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).comap
    fun v : Fin 6 => (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin (3 * 2)).symm v

namespace Statements

/-- R0377 Interchange versus independent walks on the unit-rate 4-cycle and the full-label
  comparison on connected simple graphs of order two or three with unit rates: on C₄ with unit
  rates, writing u = e^{−2t}, for every t ≥ (ln 3)/2 the worst-case total-variation distance of the
  interchange process is (7/6)u − u²/4 − u³/6 − u⁴/24 and that of four independent random walks is
  (280u + 140u² − 280u³ − 210u⁴ + 168u⁵ + 140u⁶ − 40u⁷ − 35u⁸)/256, the first is larger for every
  t ≥ (ln 10)/2, and the ε-mixing time of the interchange process is larger than that of the four
  walks for every 0 < ε < 27359/240000; with three labels and three walks, for every t ≥ (ln 3)/2
  the interchange distance is the same as with four labels and that of the walks is
  (60u + 30u² − 40u³ − 30u⁴ + 12u⁵ + 10u⁶)/64 and smaller, and the ε-mixing time of the interchange
  process is larger than that of the walks for every 0 < ε < 689/1944; on every connected simple
  graph on n ∈ {2, 3} vertices with unit rates, the distance of the interchange process is smaller
  than that of n independent random walks at every t ≥ 0 and its ε-mixing time is at most theirs for
  every 0 < ε < 1 -/
def CycleFourCounterexample : Prop :=
  (let w := unitRates (SimpleGraph.cycleGraph 4)
  let dIP := worstCaseDistance (generator (interchangeRates 4 w))
  let dRW := worstCaseDistance (generator (independentWalksRates 4 w))
  let dIP3 := worstCaseDistance (generator (interchangeRates 3 w))
  let dRW3 := worstCaseDistance (generator (independentWalksRates 3 w))
  (∀ t : ℝ, Real.log 3 / 2 ≤ t →
    dIP t = 7 / 6 * Real.exp (-2 * t) - Real.exp (-2 * t) ^ 2 / 4 - Real.exp (-2 * t) ^ 3 / 6
      - Real.exp (-2 * t) ^ 4 / 24 ∧
    dRW t = (280 * Real.exp (-2 * t) + 140 * Real.exp (-2 * t) ^ 2 - 280 * Real.exp (-2 * t) ^ 3
      - 210 * Real.exp (-2 * t) ^ 4 + 168 * Real.exp (-2 * t) ^ 5 + 140 * Real.exp (-2 * t) ^ 6
      - 40 * Real.exp (-2 * t) ^ 7 - 35 * Real.exp (-2 * t) ^ 8) / 256) ∧
  (∀ t : ℝ, Real.log 10 / 2 ≤ t → dRW t < dIP t) ∧
  (∀ ε : ℝ, 0 < ε → ε < 27359 / 240000 →
    mixingTime (generator (independentWalksRates 4 w)) ε <
      mixingTime (generator (interchangeRates 4 w)) ε) ∧
  (∀ t : ℝ, Real.log 3 / 2 ≤ t →
    dIP3 t = dIP t ∧
    dRW3 t = (60 * Real.exp (-2 * t) + 30 * Real.exp (-2 * t) ^ 2 - 40 * Real.exp (-2 * t) ^ 3
      - 30 * Real.exp (-2 * t) ^ 4 + 12 * Real.exp (-2 * t) ^ 5 + 10 * Real.exp (-2 * t) ^ 6) / 64 ∧
    dRW3 t < dIP3 t) ∧
  ∀ ε : ℝ, 0 < ε → ε < 689 / 1944 →
    mixingTime (generator (independentWalksRates 3 w)) ε <
      mixingTime (generator (interchangeRates 3 w)) ε) ∧
  ∀ (n : ℕ), 2 ≤ n → n ≤ 3 → ∀ G : SimpleGraph (Fin n), G.Connected →
    (∀ t : ℝ, 0 ≤ t → worstCaseDistance (generator (interchangeRates n (unitRates G))) t <
      worstCaseDistance (generator (independentWalksRates n (unitRates G))) t) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      mixingTime (generator (interchangeRates n (unitRates G))) ε ≤
        mixingTime (generator (independentWalksRates n (unitRates G))) ε

/-- R0378 Interchange process slower than independent walks on the triangular prism: on K₃ □ K₂ with
  unit rates, the worst-case total-variation distances d_IP of the interchange process and d_RW of
  six independent random walks satisfy d_RW(10) < (31/32)e^{−20} < d_IP(10) and d_RW(t) < d_IP(t)
  for every t ≥ 7/2, the ε-mixing time of the interchange process is larger than that of the six
  walks for every 0 < ε ≤ (99/100)e^{−7}, and for every t ≥ 0,
  |d_RW(t) − (15/16)e^{−2t}| ≤ 108e^{−3t} and
  e^{−2t} − e^{−(7−√13)t}/2 ≤ d_IP(t) ≤ e^{−2t} + 14e^{−5t/2}; with five labels and five walks, for
  every t ≥ 0 the interchange distance is d_IP(t) and the distance d₅(t) of the walks satisfies
  |d₅(t) − (15/16)e^{−2t}| ≤ 108e^{−3t}, with d₅(t) < d_IP(t) for every t ≥ 7/2, and the ε-mixing
  time of the interchange process is larger than that of the five walks for every
  0 < ε ≤ (99/100)e^{−7} -/
def PrismCounterexample : Prop :=
  let w := unitRates triangularPrism
  let dIP := worstCaseDistance (generator (interchangeRates 6 w))
  let dRW := worstCaseDistance (generator (independentWalksRates 6 w))
  let dIP5 := worstCaseDistance (generator (interchangeRates 5 w))
  let dRW5 := worstCaseDistance (generator (independentWalksRates 5 w))
  dRW 10 < 31 / 32 * Real.exp (-20) ∧ 31 / 32 * Real.exp (-20) < dIP 10 ∧
  (∀ t : ℝ, 7 / 2 ≤ t → dRW t < dIP t) ∧
  (∀ ε : ℝ, 0 < ε → ε ≤ 99 / 100 * Real.exp (-7) →
    mixingTime (generator (independentWalksRates 6 w)) ε <
      mixingTime (generator (interchangeRates 6 w)) ε) ∧
  (∀ t : ℝ, 0 ≤ t →
    |dRW t - 15 / 16 * Real.exp (-2 * t)| ≤ 108 * Real.exp (-3 * t) ∧
    Real.exp (-2 * t) - 1 / 2 * Real.exp (-(7 - Real.sqrt 13) * t) ≤ dIP t ∧
    dIP t ≤ Real.exp (-2 * t) + 14 * Real.exp (-5 / 2 * t)) ∧
  (∀ t : ℝ, 0 ≤ t →
    dIP5 t = dIP t ∧ |dRW5 t - 15 / 16 * Real.exp (-2 * t)| ≤ 108 * Real.exp (-3 * t)) ∧
  (∀ t : ℝ, 7 / 2 ≤ t → dRW5 t < dIP5 t) ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ 99 / 100 * Real.exp (-7) →
    mixingTime (generator (independentWalksRates 5 w)) ε <
      mixingTime (generator (interchangeRates 5 w)) ε

/-- R0379 Additive upper bound for interchange mixing in terms of exclusion at half the error: for
  all n ≥ 2, symmetric nonnegative rates w_ij (1 ≤ i, j ≤ n) with zero diagonal and connected
  support, with single-walk spectral gap γ, all 1 ≤ k ≤ n and 0 < ε ≤ 1/4, the ε-mixing time of the
  interchange process with k labels is at most the ε/2-mixing time of the exclusion process with k
  particles plus 53290 γ^{−1} ln(k/ε) -/
def InterchangeVersusExclusion : Prop :=
  ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      mixingTime (generator (interchangeRates k w)) ε ≤
        mixingTime (generator (exclusionRates k w)) (ε / 2) +
          53290 / spectralGap w * Real.log (k / ε)

end Statements

end B0155
