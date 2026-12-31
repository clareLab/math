module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace B0135

open Filter Topology MeasureTheory

def IsResidualChain {G : Type*} [Group G] (c : ℕ → Subgroup G) : Prop :=
  (∀ j, (c j).Normal) ∧ (∀ j, (c j).FiniteIndex) ∧ Antitone c ∧ ⨅ j, c j = ⊥


noncomputable def logCard (n : ℕ) : EReal := if n = 0 then ⊥ else (Real.log n : EReal)

def shift {G A : Type*} [Group G] (g : G) (x : G → A) : G → A := fun h => x (g⁻¹ * h)

def cylinder {G A : Type*} (W : Finset G) (a : W → A) : Set (G → A) :=
  {x | ∀ w : W, x w = a w}

def nameOn {Γ V A : Type*} [Group Γ] [MulAction Γ V] (φ : V → A) (v : V) : Γ → A :=
  fun g => φ (g⁻¹ • v)

noncomputable def topEntropyOn {Γ A : Type*} [Group Γ] (V : ℕ → Type*) [∀ j, MulAction Γ (V j)]
    (X : Set (Γ → A)) : EReal :=
  ⨅ (W : Finset Γ) (δ : ℝ) (_ : 0 < δ), limsup (fun j =>
    logCard {φ : V j → A |
      ({v : V j | ¬ ∃ x ∈ X, ∀ w ∈ W, x w = nameOn φ v w}.ncard : ℝ) ≤ δ * Nat.card (V j)}.ncard /
      (Nat.card (V j) : EReal)) atTop

noncomputable def frequencyOn {Γ V A : Type*} [Group Γ] [MulAction Γ V] (φ : V → A)
    (W : Finset Γ) (a : W → A) : ℝ :=
  ({v : V | nameOn φ v ∈ cylinder W a}.ncard : ℝ) / Nat.card V

noncomputable def relMeasureEntropyOn {Γ A A' : Type*} [Group Γ] [MeasurableSpace A]
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] (μ : Measure (Γ → A)) (q : A → A') : EReal :=
  ⨅ (W : Finset Γ) (ε : ℝ) (_ : 0 < ε), limsup (fun j =>
    logCard ((fun φ : V j → A => q ∘ φ) ''
      {φ : V j → A | ∀ a : W → A, |frequencyOn φ W a - (μ (cylinder W a)).toReal| < ε}).ncard /
      (Nat.card (V j) : EReal)) atTop

noncomputable def topEntropy {G A : Type*} [Group G] (X : Set (G → A))
    (c : ℕ → Subgroup G) : EReal :=
  topEntropyOn (fun j => G ⧸ c j) X

def coinducedShift {G A : Type*} [Group G] (H : Subgroup G) (X : Set (H → A)) : Set (G → A) :=
  {y | ∀ g : G, (fun h : H => y (g * h)) ∈ X}

noncomputable def cosetOffset {G : Type*} [Group G] (H : Subgroup G) (g : G) : H :=
  (QuotientGroup.mk_out_eq_mul H g).choose⁻¹

noncomputable def coinducedShiftMeasure {G A : Type*} [Group G] [MeasurableSpace A]
    (H : Subgroup G) (μ : Measure (H → A)) [IsProbabilityMeasure μ] : Measure (G → A) :=
  (Measure.infinitePi fun _ : G ⧸ H => μ).map fun x g => x (g : G ⧸ H) (cosetOffset H g)

def IsShiftInvariant {H A : Type*} [Group H] [MeasurableSpace A] (μ : Measure (H → A)) :
    Prop :=
  ∀ h : H, μ.map (shift h) = μ

def IsShiftErgodic {H A : Type*} [Group H] [MeasurableSpace A] (μ : Measure (H → A)) :
    Prop :=
  ∀ E : Set (H → A), MeasurableSet E → (∀ h : H, shift h ⁻¹' E = E) → μ E = 0 ∨ μ E = 1

structure FinitePartition (X : Type*) [MeasurableSpace X] where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  cell : X → ι
  measurable : ∀ i, MeasurableSet (cell ⁻¹' {i})

attribute [instance] FinitePartition.fintype FinitePartition.decEq

def partCode {Γ X ι : Type*} [Group Γ] [MulAction Γ X] (cell : X → ι) (W : Finset Γ) (x : X) :
    W → ι :=
  fun s => cell ((s : Γ)⁻¹ • x)

open Classical in
noncomputable def partitionHom {Γ X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]
    (μ : Measure X) (α : FinitePartition X) (F : Finset Γ) (δ : ℝ) (V : Type*) [MulAction Γ V] :
    Set (V → Set.range (partCode α.cell (insert 1 F))) :=
  {θ | (∀ s (hs : s ∈ F), (∑ a : α.ι, ({w : V |
        (((θ (s⁻¹ • w)).1 ⟨1, Finset.mem_insert_self 1 F⟩ = a) ≠
         ((θ w).1 ⟨s, Finset.mem_insert_of_mem hs⟩ = a))}.ncard : ℝ)) < δ * Nat.card V) ∧
    (∑ᶠ c : Set.range (partCode α.cell (insert 1 F)),
      |({v : V | θ v = c}.ncard : ℝ) / Nat.card V -
        (μ (partCode α.cell (insert 1 F) ⁻¹' {c.1})).toReal|) < δ}

open Classical in
noncomputable def relPartitionEntropy {Γ X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] (μ : Measure X) (ξ α : FinitePartition X)
    (f : α.ι → ξ.ι) : EReal :=
  ⨅ (F : Finset Γ) (δ : ℝ) (_ : 0 < δ), limsup (fun j =>
    logCard ((fun θ v => f ((θ v).1 ⟨1, Finset.mem_insert_self 1 F⟩)) ''
      partitionHom μ α F δ (V j)).ncard / (Nat.card (V j) : EReal)) atTop

noncomputable def partitionEntropy {Γ X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] (μ : Measure X) : EReal :=
  ⨆ ξ : FinitePartition X, ⨅ (α : FinitePartition X) (f : α.ι → ξ.ι) (_ : ξ.cell = f ∘ α.cell),
    relPartitionEntropy (Γ := Γ) V μ ξ α f

def CoinducedSpace {G : Type*} [Group G] (H : Subgroup G) (Z : Type*) [MulAction H Z] : Type _ :=
  {y : G → Z // ∀ (g : G) (h : H), y (g * h) = h⁻¹ • y g}

instance {G : Type*} [Group G] (H : Subgroup G) (Z : Type*) [MulAction H Z] :
    MulAction G (CoinducedSpace H Z) where
  smul g y := ⟨fun x => y.1 (g⁻¹ * x), fun x h => by simpa [mul_assoc] using y.2 (g⁻¹ * x) h⟩
  one_smul y := by
    apply Subtype.ext
    funext x
    show y.1 (1⁻¹ * x) = y.1 x
    simp
  mul_smul g g' y := by
    apply Subtype.ext
    funext x
    show y.1 ((g * g')⁻¹ * x) = y.1 (g'⁻¹ * (g⁻¹ * x))
    simp [mul_assoc]

instance {G : Type*} [Group G] (H : Subgroup G) (Z : Type*) [MulAction H Z] [MeasurableSpace Z] :
    MeasurableSpace (CoinducedSpace H Z) :=
  Subtype.instMeasurableSpace

noncomputable def coinducedSpaceMeasure {G : Type*} [Group G] (H : Subgroup G) {Z : Type*}
    [MulAction H Z] [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] :
    Measure (CoinducedSpace H Z) :=
  (Measure.infinitePi fun _ : G ⧸ H => μ).comap fun y c => y.1 c.out


namespace Statements

/-- R0331 Coinduction preserves sofic entropy along finite quotients: let H be a subgroup of
  infinite index of a countable group G and (G_j) a descending chain of normal subgroups of finite
  index of G with trivial intersection and ⋂_j HG_j = H, the H-sets G/G_j carrying the restricted
  action. For every action of H by measurable maps on a standard Borel space Z preserving a
  probability measure μ, the sofic measure entropy in Kerr's partition form of the coinduced action
  of G with the coinduced measure along G/G_j equals that of the action of H along G/G_j. For every
  finite alphabet A, closed shift-invariant X ⊆ A^H, shift-invariant probability measure μ on A^H
  and map q on A, with Y ⊆ A^G the coinduced subshift and ν the coinduced measure: the topological
  sofic entropies of Y along G/G_j, of X along G/G_j and of X along H/(H ∩ G_j) agree; Bowen's sofic
  measure entropy of ν along G/G_j, with microstates counted after composing with q, equals that of
  μ along G/G_j, which is at least that of μ along H/(H ∩ G_j), with equality if μ is ergodic -/
def CoinductionEntropy : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (H : Subgroup G) (c : ℕ → Subgroup G),
    IsResidualChain c → ⨅ j, (H ⊔ c j) = H → H.index = 0 →
    (∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] [MulAction H Z]
      (μ : Measure Z) [IsProbabilityMeasure μ],
      (∀ h : H, Measurable (h • · : Z → Z)) → (∀ h : H, μ.map (h • ·) = μ) →
      partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) =
        partitionEntropy (Γ := H) (fun j => G ⧸ c j) μ) ∧
    ∀ (A A' : Type) [Fintype A] [DecidableEq A] [Nonempty A] [TopologicalSpace A]
      [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A] (X : Set (H → A))
      (μ : Measure (H → A)) [IsProbabilityMeasure μ] (q : A → A'),
      IsClosed X → (∀ h : H, shift h '' X ⊆ X) → IsShiftInvariant μ →
      topEntropy (coinducedShift H X) c = topEntropyOn (Γ := H) (fun j => G ⧸ c j) X ∧
      topEntropyOn (Γ := H) (fun j => G ⧸ c j) X = topEntropy X (fun j => (c j).subgroupOf H) ∧
      relMeasureEntropyOn (fun j => G ⧸ c j) (coinducedShiftMeasure H μ) q =
        relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q ∧
      relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q ≤
        relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q ∧
      (IsShiftErgodic μ → relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q =
        relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q)

end Statements

end B0135
