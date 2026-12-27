module

public import B0047.Statements.Main

@[expose] public section

namespace B0170

open B0047

def IsSymTable {L : Type} [Fintype L] [DecidableEq L] (t : Finset L → ℝ) : Prop :=
  t ∅ = 0 ∧ ∀ X, t Xᶜ = t X

def IsStronglySubadditive {V : Type} [DecidableEq V] (h : Finset V → ℝ) : Prop :=
  ∀ X Y : Finset V, h (X ∪ Y) + h (X ∩ Y) ≤ h X + h Y

def SatisfiesMonogamy {V : Type} [DecidableEq V] (h : Finset V → ℝ) : Prop :=
  ∀ X Y Z : Finset V, Disjoint X Y → Disjoint X Z → Disjoint Y Z → tripartiteInfo h X Y Z ≤ 0

def grouped {V L : Type} [Fintype V] [DecidableEq L] (h : Finset V → ℝ) (φ : V → L) :
    Finset L → ℝ :=
  fun S => h (Finset.univ.filter fun v => φ v ∈ S)

inductive Site3
  | a | b | c | d | e
  deriving DecidableEq

instance : Fintype Site3 :=
  ⟨{.a, .b, .c, .d, .e}, fun x => by cases x <;> decide⟩

inductive Party3
  | A | B | C | D
  deriving DecidableEq

instance : Fintype Party3 :=
  ⟨{.A, .B, .C, .D}, fun x => by cases x <;> decide⟩

def place3 : (Fin 2 × Fin 4) ⊕ (Fin 2 × Fin 3 × Fin 2) → Site3
  | .inl (_, s) => ![.a, .b, .c, .d] s
  | .inr (_, x, s) => if s = 0 then ![.a, .b, .c] x else .e

noncomputable def state3 (x : (Fin 2 × Fin 4) ⊕ (Fin 2 × Fin 3 × Fin 2) → Fin 2) : ℂ :=
  (∏ j : Fin 2, ghzAmp fun s => x (.inl (j, s))) *
    ∏ j : Fin 2, ∏ y : Fin 3, ghzAmp fun s => x (.inr (j, y, s))

noncomputable def bulk3 (U : Finset Site3) : ℝ :=
  entropy (Finset.univ.filter fun r => place3 r ∈ U) state3 / Real.log 2

def Party3.site : Party3 → Site3
  | .A => .a
  | .B => .b
  | .C => .c
  | .D => .d

noncomputable def weight3 : Site3 ⊕ Party3 → Site3 ⊕ Party3 → ℝ
  | .inl u, .inr p => if u = p.site then 10 else if u = .e ∧ p = .A then 1 else 0
  | .inr p, .inl u => if u = p.site then 10 else if u = .e ∧ p = .A then 1 else 0
  | _, _ => 0

noncomputable def boundary3 : Finset Party3 → ℝ :=
  minGeneralizedEntropy weight3 bulk3

def ineq3 (t : Finset Party3 → ℝ) : ℝ :=
  t {.A} + t {.B} + t {.C} + t {.A, .B, .C} - 8 * tripartiteInfo t {.A} {.B} {.C}

noncomputable def weight3pad (k : ℕ) :
    Site3 ⊕ (Party3 ⊕ Fin k) → Site3 ⊕ (Party3 ⊕ Fin k) → ℝ
  | .inl u, .inr (.inl p) => weight3 (.inl u) (.inr p)
  | .inr (.inl p), .inl u => weight3 (.inr p) (.inl u)
  | _, _ => 0

def ineq3pad (k : ℕ) (t : Finset (Party3 ⊕ Fin k) → ℝ) : ℝ :=
  t {.inl .A} + t {.inl .B} + t {.inl .C} + t {.inl .A, .inl .B, .inl .C} -
    8 * tripartiteInfo t {.inl .A} {.inl .B} {.inl .C}

def quad35 : Fin 35 → Fin 4 → Site5 :=
  ![![.a, .b, .c, .d], ![.a, .b, .c, .e], ![.a, .b, .c, .f], ![.a, .b, .c, .g],
    ![.a, .b, .d, .e], ![.a, .b, .d, .f], ![.a, .b, .d, .g], ![.a, .b, .e, .f],
    ![.a, .b, .e, .g], ![.a, .b, .f, .g], ![.a, .c, .d, .e], ![.a, .c, .d, .f],
    ![.a, .c, .d, .g], ![.a, .c, .e, .f], ![.a, .c, .e, .g], ![.a, .c, .f, .g],
    ![.a, .d, .e, .f], ![.a, .d, .e, .g], ![.a, .d, .f, .g], ![.a, .e, .f, .g],
    ![.b, .c, .d, .e], ![.b, .c, .d, .f], ![.b, .c, .d, .g], ![.b, .c, .e, .f],
    ![.b, .c, .e, .g], ![.b, .c, .f, .g], ![.b, .d, .e, .f], ![.b, .d, .e, .g],
    ![.b, .d, .f, .g], ![.b, .e, .f, .g], ![.c, .d, .e, .f], ![.c, .d, .e, .g],
    ![.c, .d, .f, .g], ![.c, .e, .f, .g], ![.d, .e, .f, .g]]

def pair21 : Fin 21 → Fin 2 → Site5 :=
  ![![.a, .b], ![.a, .c], ![.a, .d], ![.a, .e], ![.a, .f], ![.a, .g], ![.b, .c], ![.b, .d],
    ![.b, .e], ![.b, .f], ![.b, .g], ![.c, .d], ![.c, .e], ![.c, .f], ![.c, .g], ![.d, .e],
    ![.d, .f], ![.d, .g], ![.e, .f], ![.e, .g], ![.f, .g]]

noncomputable def f4MdsAmp (y : Fin 4 → Fin 2 × Fin 2) : ℂ :=
  if y 2 = y 0 + y 1 ∧ y 3 = ((y 0).1 + (y 1).2, (y 0).2 + (y 1).1 + (y 1).2) then 1 / 4
  else 0

abbrev Reg152 := Fin 19 × Fin 4 × Fin 2

noncomputable def state152 (x : Reg152 → Fin 2) : ℂ :=
  ∏ j : Fin 19, if j = 0 then ∏ b : Fin 2, ghzAmp (fun s => x (0, s, b))
    else f4MdsAmp fun s => (x (j, s, 0), x (j, s, 1))

abbrev ProductRegister := (Fin 160 × Fin 19 × Fin 4 × Fin 2) ⊕ (Fin 35 × Fin 4 × Fin 2) ⊕
  (Fin 21 × Fin 2 × Fin 2)

instance : DecidableEq ProductRegister :=
  @instDecidableEqSum _ _ inferInstance inferInstance

instance : Fintype ProductRegister :=
  @instFintypeSum _ _ inferInstance inferInstance

def productPlace : ProductRegister → Site5
  | .inl (_, j, s, _) => place5 j s
  | .inr (.inl (m, s, _)) => quad35 m s
  | .inr (.inr (p, s, _)) => pair21 p s

noncomputable def productState (x : ProductRegister → Fin 2) : ℂ :=
  (∏ c : Fin 160, ∏ j : Fin 19, if j = 0 then ∏ b : Fin 2, ghzAmp (fun s => x (.inl (c, 0, s, b)))
      else f4MdsAmp fun s => (x (.inl (c, j, s, 0)), x (.inl (c, j, s, 1)))) *
    (∏ m : Fin 35, f4MdsAmp fun s => (x (.inr (.inl (m, s, 0))), x (.inr (.inl (m, s, 1))))) *
    ∏ p : Fin 21, ∏ b : Fin 2, ghzAmp fun s => x (.inr (.inr (p, s, b)))

noncomputable def bulkBase4 {κ : Type} [Fintype κ] [DecidableEq κ] (place : κ → Site5)
    (ψ : (κ → Fin 2) → ℂ) (U : Finset Site5) : ℝ :=
  entropy (Finset.univ.filter fun r => place r ∈ U) ψ / Real.log 4

noncomputable def starWeight (c d : ℝ) : Site5 ⊕ Party5 → Site5 ⊕ Party5 → ℝ
  | .inl u, .inr p => if u = p.site then c else if u = .g then d else 0
  | .inr p, .inl u => if u = p.site then c else if u = .g then d else 0
  | _, _ => 0

namespace Statements

/-- R0429 A 20-qubit counterexample to transfer of a single holographic entropy inequality for every
  n ≥ 3 parties, sharpening R0105, and transfer for at most two parties from normalized
  complement-symmetric submodular bulk tables: for finite sets V of sites and L of at most three
  labels, symmetric nonnegative edge weights on V ⊔ L and a real table h on the subsets of V with
  h(∅) = 0, h(V ∖ W) = h(W) and h(X ∪ Y) + h(X ∩ Y) ≤ h(X) + h(Y), the table H(S) = min_{W ⊆ V}
  [h(W) + total weight of the edges with exactly one end in W ∪ S] is the table of min-cut entropies
  of a graph with nonnegative edge weights and the labels as boundary vertices; and for every k ≥ 0,
  with labels A, B, C, D and k further labels, F(t) = t(A) + t(B) + t(C) + t(ABC) − 8I₃(A:B:C) for
  tables t on label subsets, I₃ the tripartite information, five sites a, …, e carrying the qubit
  state (GHZ_abcd ⊗ GHZ_ae ⊗ GHZ_be ⊗ GHZ_ce)^{⊗2}, h(U) the base-2 von Neumann entropy of its
  marginal on the sites in U and H(S) the minimum over sets W of sites of h(W) plus the weight of
  the edge cut of W ∪ S in the graph joining x to X with weight 10 for x = a, b, c, d and e to A
  with weight 1, F ≥ 0 is a (3 + k)-party holographic entropy inequality, F(S ↦ h(φ⁻¹(S))) ≥ 0 for
  every map φ from the sites to the labels, and F(H) = −1 -/
def SingleInequalityThreshold : Prop :=
  (∀ (V L : Type) [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (w : V ⊕ L → V ⊕ L → ℝ) (h : Finset V → ℝ),
    Fintype.card L ≤ 3 → (∀ u v, w u v = w v u) → (∀ u v, 0 ≤ w u v) →
    IsSymTable h → IsStronglySubadditive h → IsMinCutTable (minGeneralizedEntropy w h)) ∧
  ∀ k : ℕ, IsHolographicEntropyInequality (ineq3pad k) ∧
    (∀ φ : Site3 → Party3 ⊕ Fin k, 0 ≤ ineq3pad k (grouped bulk3 φ)) ∧
    ineq3pad k (minGeneralizedEntropy (weight3pad k) bulk3) = -1

/-- R0430 The inequality of R0104 fails on the boundary for an open set of pure qubit bulk states
  whose surjective groupings lie in the relative interior of the five-party holographic entropy
  cone, with only site-to-label edges: let ψ be the tensor product, on 24684 qubits each placed at
  one of seven sites a, …, g, of 160 copies of the 152-qubit state GHZ_acef^{⊗2} ⊗ ⨂_J χ_J, with χ =
  (1/4)Σ_{x,y∈𝔽₄} |x, y, x + y, x + ωy⟩ (ω² = ω + 1, |u + vω⟩ = |u,v⟩ for u,v ∈ 𝔽₂) placed on the
  sites of J in order and J running over the eighteen quadruples of R0104 in its order, of χ_J for
  each of the 35 four-sets J of sites in alphabetical order and of GHZ_J^{⊗2} for each of the 21
  pairs J of sites; let h(U) be the base-4 von Neumann entropy of the marginal of ψ on the sites in
  U and H(S) the minimum over sets W of sites of h(W) plus the weight of the edge cut of W ∪ S in
  the graph joining x to X with weight 6400 for x = a, …, f and g to each of A, …, F with weight 16;
  then with the 152-qubit state in place of ψ and weights 40 and 1/10 in place of 6400 and 16, h and
  H are the tables h and H of R0104; ψ is a unit vector, the two sides of the inequality of R0104 at
  H are 31936 and 31938, respectively, and there is ε > 0 such that for every unit vector ψ′ with
  |ψ′(x) − ψ(x)| < ε for all computational basis strings x, with h and H taken at ψ′, for every map
  φ from the sites to {A, …, F} the table S ↦ h(φ⁻¹(S)) satisfies every five-party holographic
  entropy inequality, for every surjective such φ so does every table t with t(∅) = 0, t({A, …, F} ∖
  S) = t(S) and |t(S) − h(φ⁻¹(S))| ≤ 1/224 for all S, and the right side of the inequality of R0104
  at H exceeds its left side by at least 431/224 -/
def RobustFivePartyViolation : Prop :=
  bulkBase4 (fun r : Reg152 => place5 r.1 r.2.1) state152 = bulk5 ∧
    minGeneralizedEntropy (starWeight 40 (1 / 10))
      (bulkBase4 (fun r : Reg152 => place5 r.1 r.2.1) state152) = boundary5 ∧
    (∑ x, ‖productState x‖ ^ 2 = 1) ∧
    ineq5Left (minGeneralizedEntropy (starWeight 6400 16) (bulkBase4 productPlace productState)) =
      31936 ∧
    ineq5Right (minGeneralizedEntropy (starWeight 6400 16) (bulkBase4 productPlace productState)) =
      31938 ∧
    ∃ ε > 0, ∀ ψ' : (ProductRegister → Fin 2) → ℂ, ∑ x, ‖ψ' x‖ ^ 2 = 1 →
      (∀ x, ‖ψ' x - productState x‖ < ε) →
      (∀ φ : Site5 → Party5,
        SatisfiesHolographicEntropyInequalities (grouped (bulkBase4 productPlace ψ') φ)) ∧
      (∀ φ : Site5 → Party5, Function.Surjective φ → ∀ t : Finset Party5 → ℝ, IsSymTable t →
        (∀ S, |t S - grouped (bulkBase4 productPlace ψ') φ S| ≤ 1 / 224) →
        SatisfiesHolographicEntropyInequalities t) ∧
      ineq5Left (minGeneralizedEntropy (starWeight 6400 16) (bulkBase4 productPlace ψ')) +
          431 / 224 ≤
        ineq5Right (minGeneralizedEntropy (starWeight 6400 16) (bulkBase4 productPlace ψ'))

end Statements

end B0170
