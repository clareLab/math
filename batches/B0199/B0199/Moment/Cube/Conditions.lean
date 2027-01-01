module

public import B0199.Moment.Cube.Records
public import B0199.Moment.Local.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet)

def StrictLabelInjective : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ) (fr : Shape D d m) (x : ActiveTuple m D.F) (k : ℕ),
    1 ≤ k → fr.IsAdmissible x → ∀ θ ∈ representatives D d.lattice k (fr.twistAt x),
    ∀ θ' ∈ representatives D d.lattice k (fr.twistAt x),
    fr.strictLabel k x θ = fr.strictLabel k x θ' → θ = θ'

def LiftLabelCount : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ) (fr : Shape D d m) (x : ActiveTuple m D.F),
    fr.IsAdmissible x → ∀ (i j : ℕ) (h : i ≤ j), 1 ≤ i →
    ∀ c ∈ representatives D d.lattice i (fr.twistAt x),
    let n := {ℓ | ∃ θ ∈ representatives D d.lattice j (fr.twistAt x),
      (∀ g, residueMap D d.lattice h (θ g) = c g) ∧ fr.strictLabel j x θ = ℓ}
    n.Finite ∧ (n.ncard = 0 ∨ ∃ e : ℕ, n.ncard = D.p ^ e)

def StrictLabelCount : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m k : ℕ), ∃ C : ℕ, ∀ (fr : Shape D d m)
    (x : ActiveTuple m D.F), fr.IsAdmissible x →
    let n := {ℓ | ∃ θ ∈ representatives D d.lattice k (fr.twistAt x), fr.strictLabel k x θ = ℓ}
    n.Finite ∧ n.ncard ≤ C ^ (1 + fr.inactive.card)

def FirstEligibleChoice : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m R : ℕ) (H : ℝ), 3 ≤ m → ∀ χ ∈ Good D m H,
    ∀ τ ∈ representatives D d.lattice 2 χ,
    (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g) →
    IsFull d 2 H χ τ →
    ∃! q : (fr : Shape D d m) × (fr.TablePosition → fr.TablePosition → fr.TableEntry) ×
        fr.StrictLabel 2 × ActiveTuple m D.F,
      q.1.H = H ∧ q.1.R = R ∧ q.1.IsAdmissible q.2.2.2 ∧ q.1.table q.2.2.2 = q.2.1 ∧
      q.1.strictLabel 2 q.2.2.2 τ = q.2.2.1 ∧ q.1.IsFirstEligible q.2.2.1 ∧
      q.1.twistAt q.2.2.2 = χ ∧ q.1.labelledRep q.2.2.2 2 q.2.2.1 = τ

def SpecifiedFacts : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ) (fr : Shape D d m) (spec : fr.Specification)
    (x : ActiveTuple m D.F), fr.SatisfiesFixed spec x →
    fr.twistAt x ∈ charSample D.p D.L (enlargedSet D) fr.H ∧
    Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1 (regConst D).2
      fr.H (fr.twistAt x) ∧
    Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
      (regConstK D m).2 fr.H (fr.twistAt x) ∧
    0 < fullCount d fr.H (fr.twistAt x) ∧ fullCount d fr.H (fr.twistAt x) ≤ fr.R ∧
    allowedCount D d.lattice (fr.twistAt x) ≤ fr.R ∧
    fr.labelledRep x 2 spec.column ∈ representatives D d.lattice 2 (fr.twistAt x) ∧
    fr.strictLabel 2 x (fr.labelledRep x 2 spec.column) = spec.column ∧
    (∀ θ ∈ representatives D d.lattice 2 (fr.twistAt x), fr.strictLabel 2 x θ = spec.column →
      θ = fr.labelledRep x 2 spec.column) ∧
    (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (fr.labelledRep x 2 spec.column g) =
      d.column g) ∧
    IsFull d 2 fr.H (fr.twistAt x) (fr.labelledRep x 2 spec.column) ∧
    fr.IsFirstEligible (fr.strictLabel 2 x (fr.labelledRep x 2 spec.column))

def TableCount : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ), ∃ C : ℕ, ∀ fr : Shape D d m,
    let T := {t | ∃ x, fr.IsAdmissible x ∧ fr.table x = t}
    T.Finite ∧ T.ncard ≤ C ^ ((1 + fr.inactive.card) ^ 2)

def SeparatingSetSpec : Prop :=
  ∀ (D : Datum) (d : LowDatum D), ∃ C : ℕ, ∀ Z : Finset (PrimeIdeal D.F),
    IsSeparatingSet d ↑Z ↑(separatingSet d ↑Z) ∧ (separatingSet d ↑Z).card ≤ C * (1 + Z.card)

def MissingCornerClosureP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ) (fr : Shape D d m) (spec : fr.Specification), 3 ≤ m →
    ∀ (x y : B0198.Sums.Points fr.prefixAxes) (a r : fr.axisA.carrier)
      (b s : fr.axisB.carrier),
    B0198.Sums.apart fr.prefixAxes x y → a ≠ r → b ≠ s →
    B0198.Sums.boundary fr.prefixAxes (fr.specifiedFixed spec) x y a r b s →
      fr.specifiedFixed spec x a b

def PrefixControlP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ) (fr : Shape D d m) (spec : fr.Specification)
    (t₀ t₁ : Fin (m - 2) → PrimeIdeal D.F) (A B : PrimeIdeal D.F), 3 ≤ m →
    (∀ i, t₀ i ≠ t₁ i) → (∀ ε, fr.SatisfiesFixed spec (prefixTuple t₀ t₁ A B ε)) →
    (∃! f, PrefixProblemP d ↑fr.separators (fun i => (t₀ i, t₁ i))
      (fr.prefixDifference t₀ t₁) f) ∧
    ∀ f, PrefixProblemP d ↑fr.separators (fun i => (t₀ i, t₁ i)) (fr.prefixDifference t₀ t₁) f →
      IsSplitIn (prefixFieldP d (fr.prefixDifference t₀ t₁) f) A ∧
        IsSplitIn (prefixFieldP d (fr.prefixDifference t₀ t₁) f) B

def CubePhaseP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ) (fr : Shape D d m) (spec : fr.Specification)
    (t₀ t₁ : ActiveTuple m D.F) (K : ControlData D d m) (c : (ZMod D.p)ˣ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle),
    3 ≤ m → (-1 : ℤˣ) ^ m = levelSign D d.lattice → (∀ s, t₀ s ≠ t₁ s) →
    (∀ ε, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε)) → fr.IsCubeControl spec t₀ t₁ K →
    Local.RelationErrorCharacter D c F₀ →
    ∑ ε : Cube (Position m), cornerSign m ε • phaseValueP d (fr.twistAt (cubeCorner t₀ t₁ ε)) m F₀
        (fr.labelledRep (cubeCorner t₀ t₁ ε) 2 spec.column) =
      (((c₀ D c * (xiForm D d.lattice (m - 2) (K.ZA (selPhi D (t₁ (posB m)))) (fr.cubeZB spec) -
        xiForm D d.lattice (m - 2) (K.ZA (selPhi D (t₀ (posB m)))) (fr.cubeZB spec))).val : ℚ) /
          D.p : ℚ)

end B0199.Moment.Cube
