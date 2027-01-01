module

public import B0199.Moment.Cube.SeparatingSet
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open Topology Filter

section Invariance

variable {G X : Type} [Group G]

def invarianceSubgroup (V : G → X) : Subgroup G where
  carrier := {k | ∀ x y, V (x * k * y) = V (x * y)}
  one_mem' := fun x y => by rw [mul_one]
  mul_mem' := fun {a b} ha hb x y => by
    rw [show x * (a * b) * y = x * a * (b * y) by group, ha, ← mul_assoc, hb]
  inv_mem' := fun {a} ha x y => by
    have h := ha (x * a⁻¹) y
    rw [show x * a⁻¹ * a * y = x * y by group] at h
    exact h.symm

theorem mem_invarianceSubgroup {V : G → X} {k : G} :
    k ∈ invarianceSubgroup V ↔ ∀ x y, V (x * k * y) = V (x * y) := Iff.rfl

theorem invarianceSubgroup_normal (V : G → X) : (invarianceSubgroup V).Normal where
  conj_mem n hn g x y := by
    rw [show x * (g * n * g⁻¹) * y = x * g * n * (g⁻¹ * y) by group, hn,
      show x * g * (g⁻¹ * y) = x * y by group]

theorem invarianceSubgroup_right {V : G → X} {k : G} (hk : k ∈ invarianceSubgroup V) (g : G) :
    V (g * k) = V g := by
  have h := hk g 1
  rwa [mul_one, mul_one] at h

theorem isOpen_invarianceSubgroup [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {V : G → X} (hV : IsLocallyConstant V) :
    IsOpen (invarianceSubgroup V : Set G) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have key : ∀ᶠ k in 𝓝 (1 : G), ∀ y ∈ (Set.univ : Set (G × G)),
      V (y.1 * k * y.2) = V (y.1 * y.2) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have c1 : Continuous fun z : G × (G × G) => z.2.1 * z.1 * z.2.2 := by fun_prop
    have c2 : Continuous fun z : G × (G × G) => z.2.1 * z.2.2 := by fun_prop
    have e1 := (IsLocallyConstant.iff_eventually_eq _).mp (hV.comp_continuous c1) (1, y)
    have e2 := (IsLocallyConstant.iff_eventually_eq _).mp (hV.comp_continuous c2) (1, y)
    filter_upwards [e1, e2] with z h1 h2
    simp only [Function.comp_apply, mul_one] at h1 h2
    rw [h1, h2]
  filter_upwards [key] with k hk
  exact fun x y => hk (x, y) (Set.mem_univ _)

end Invariance

variable {D : Datum}

theorem exists_galois_of_open_normal (N : Subgroup Gal(D.L/D.F)) (hN : N.Normal)
    (ho : IsOpen (N : Set Gal(D.L/D.F))) :
    ∃ M : IntermediateField D.F D.L, FiniteDimensional D.F M ∧ IsGalois D.F M ∧
      M.fixingSubgroup = N := by
  have : IsGalois D.F D.L := {}
  have hfix : (IntermediateField.fixedField N).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField
      { toSubgroup := N, isClosed' := Subgroup.isClosed_of_isOpen _ ho }
  refine ⟨IntermediateField.fixedField N, ?_, ?_, hfix⟩
  · refine (InfiniteGalois.isOpen_iff_finite _).mp ?_
    rw [hfix]
    exact ho
  · refine (InfiniteGalois.normal_iff_isGalois _).mp ?_
    rw [hfix]
    exact hN

theorem exists_galois_of_locallyConstant {X : Type} {V : Gal(D.L/D.F) → X}
    (hV : IsLocallyConstant V) :
    ∃ M : IntermediateField D.F D.L, FiniteDimensional D.F M ∧ IsGalois D.F M ∧
      M.fixingSubgroup = invarianceSubgroup V := by
  have : IsGalois D.F D.L := {}
  exact exists_galois_of_open_normal _ (invarianceSubgroup_normal V)
    (isOpen_invarianceSubgroup hV)

end B0199.Moment.Cube
