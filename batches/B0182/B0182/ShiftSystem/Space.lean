module

public import B0182.ShiftSystem.Subgroup
public import B0182.ShiftSystem.Haar
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

namespace B0182

open MeasureTheory Finset B0057
open scoped BigOperators

attribute [local instance] shiftAction

variable {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E] [Fintype E] [TopologicalSpace E]
  [DiscreteTopology E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

noncomputable def restrictionHom (q : ℕ) (E : Type) [AddCommGroup E] (n : ℕ) :
    ((ℕ →₀ ZMod q) → E) →+ ((Fin n → ZMod q) → E) where
  toFun V t := V (coordinateEmbedding q n t)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NeZero q] [Fintype E] [TopologicalSpace E] [DiscreteTopology E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
theorem restrictionHom_apply (n : ℕ) (V : (ℕ →₀ ZMod q) → E) (t : Fin n → ZMod q) :
    restrictionHom q E n V t = V (coordinateEmbedding q n t) := rfl

omit [NeZero q] [Fintype E] [DiscreteTopology E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] in
theorem continuous_restrictionHom (n : ℕ) : Continuous (restrictionHom q E n) :=
  continuous_pi fun _ => continuous_apply _

omit [NeZero q] [Fintype E] [TopologicalSpace E] [DiscreteTopology E]
  [SecondCountableTopology E] [BorelSpace E] in
theorem measurable_restrictionHom (n : ℕ) : Measurable (restrictionHom q E n) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

noncomputable def shiftHom (q : ℕ) (E : Type) [AddCommGroup E] (γ : ℕ →₀ ZMod q) :
    ((ℕ →₀ ZMod q) → E) →+ ((ℕ →₀ ZMod q) → E) where
  toFun V := γ +ᵥ V
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NeZero q] [Fintype E] [TopologicalSpace E] [DiscreteTopology E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
theorem shiftHom_apply (γ : ℕ →₀ ZMod q) (V : (ℕ →₀ ZMod q) → E) :
    shiftHom q E γ V = γ +ᵥ V := rfl

omit [NeZero q] [AddCommGroup E] [Fintype E] [DiscreteTopology E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
theorem continuous_shift (γ : ℕ →₀ ZMod q) :
    Continuous fun V : (ℕ →₀ ZMod q) → E => γ +ᵥ V :=
  continuous_pi fun _ => continuous_apply _

omit [NeZero q] [AddCommGroup E] [Fintype E] [TopologicalSpace E] [DiscreteTopology E]
  [SecondCountableTopology E] [BorelSpace E] in
theorem measurable_shift (γ : ℕ →₀ ZMod q) :
    Measurable fun V : (ℕ →₀ ZMod q) → E => γ +ᵥ V :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

variable (R : AffineInvariantFamily q E)

omit [Fintype E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem isClosed_subshift : IsClosed (subshift R : Set ((ℕ →₀ ZMod q) → E)) := by
  have e : (subshift R : Set ((ℕ →₀ ZMod q) → E)) =
      ⋂ n, restrictionHom q E n ⁻¹' (R.carrier n : Set ((Fin n → ZMod q) → E)) := by
    ext V
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rfl
  rw [e]
  exact isClosed_iInter fun n => (isClosed_discrete _).preimage (continuous_restrictionHom n)

omit [Fintype E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem isClosed_diffGroup : IsClosed (diffGroup R : Set ((ℕ →₀ ZMod q) → E)) := by
  have e : (diffGroup R : Set ((ℕ →₀ ZMod q) → E)) =
      (subshift R : Set ((ℕ →₀ ZMod q) → E)) ∩
        ⋂ n, restrictionHom q E n ⁻¹' (R.derivSubgroup n 1 : Set ((Fin n → ZMod q) → E)) := by
    ext V
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rfl
  rw [e]
  exact (isClosed_subshift R).inter
    (isClosed_iInter fun n => (isClosed_discrete _).preimage (continuous_restrictionHom n))

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
instance compactSpace_subshift : CompactSpace (subshift R) :=
  isCompact_iff_compactSpace.1 (isClosed_subshift R).isCompact

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
instance compactSpace_diffGroup : CompactSpace (diffGroup R) :=
  isCompact_iff_compactSpace.1 (isClosed_diffGroup R).isCompact

variable {R}

omit [Fintype E] [TopologicalSpace E] [DiscreteTopology E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
theorem shift_mem_diffGroup (γ : ℕ →₀ ZMod q) {V : (ℕ →₀ ZMod q) → E}
    (hV : V ∈ diffGroup R) : γ +ᵥ V ∈ diffGroup R := by
  have := (diffGroup R).add_mem hV (shift_sub_mem_diffGroup hV.1 γ)
  rwa [add_sub_cancel] at this

theorem map_shift_haarOn_subshift (γ : ℕ →₀ ZMod q) :
    Measure.map (fun V => γ +ᵥ V) (haarOn (subshift R)) = haarOn (subshift R) :=
  map_haarOn_of_surjective (subshift R) (shiftHom q E γ) (continuous_shift γ)
    (fun _ hx => shift_mem_subshift γ hx)
    (fun y hy => ⟨(-γ) +ᵥ y, shift_mem_subshift _ hy, by
      rw [shiftHom_apply, vadd_vadd, add_neg_cancel, zero_vadd]⟩)

theorem map_shift_haarOn_diffGroup (γ : ℕ →₀ ZMod q) :
    Measure.map (fun V => γ +ᵥ V) (haarOn (diffGroup R)) = haarOn (diffGroup R) :=
  map_haarOn_of_surjective (diffGroup R) (shiftHom q E γ) (continuous_shift γ)
    (fun _ hx => shift_mem_diffGroup γ hx)
    (fun y hy => ⟨(-γ) +ᵥ y, shift_mem_diffGroup _ hy, by
      rw [shiftHom_apply, vadd_vadd, add_neg_cancel, zero_vadd]⟩)

open scoped Classical in
theorem integral_restriction_haarOn (n : ℕ) (G : ((Fin n → ZMod q) → E) → ℝ) :
    ∫ V, G (restrictionHom q E n V) ∂haarOn (subshift R) = 𝔼 W : R.carrier n, G W :=
  integral_comp_haarOn (subshift R) (restrictionHom q E n) (measurable_restrictionHom n)
    (R.carrier n) (fun _ hx => hx n)
    (fun y hy => ⟨fun γ => y (coordinateProjection q n γ), coordinateEmbedding_mem_subshift hy, by
      funext t
      rw [restrictionHom_apply, coordinateProjection_embedding]⟩) G

end B0182
