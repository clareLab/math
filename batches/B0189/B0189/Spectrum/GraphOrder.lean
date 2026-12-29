module

public import B0189.Spectrum.GraphSemiring
public import B0189.Spectrum.QuantumSum
public import B0189.Spectrum.CapacityComparison

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

namespace GraphClass

variable {R : Graph → Graph → Prop}

structure MonotoneOrder (R : Graph → Graph → Prop) : Prop where
  lower : ClassicalCohomomorphism ≤ R
  upper : R ≤ IdempotentCohomomorphism
  trans : ∀ {G H K}, R G H → R H K → R G K
  sum : ∀ {G H} K, R G H → R (disjointUnion G K) (disjointUnion H K)
  prod : ∀ {G H} K, R G H → R (strongProduct G K) (strongProduct H K)

theorem monotoneOrder (hr : R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism) :
    MonotoneOrder R := by
  rcases hr with rfl | rfl
  · exact ⟨le_rfl, classical_le_quantum.trans quantum_le_idempotent, classical_trans,
      classical_sum, classical_product⟩
  · exact ⟨classical_le_quantum, quantum_le_idempotent, quantum_trans, quantum_sum, quantum_product⟩

def induced (R : Graph → Graph → Prop) (x y : GraphClass) : Prop :=
  ∃ G H, x = graphClass G ∧ y = graphClass H ∧ R G H

theorem induced_of_rel {G H} (h : R G H) : induced R (graphClass G) (graphClass H) :=
  ⟨G, H, rfl, rfl, h⟩

variable (hr : MonotoneOrder R)
include hr

theorem induced_iff (G H) : induced R (graphClass G) (graphClass H) ↔ R G H := by
  refine ⟨?_, induced_of_rel⟩
  rintro ⟨A, B, ha, hb, h⟩
  exact hr.trans (hr.lower _ _ (graphClass_eq.mp ha).1)
    (hr.trans h (hr.lower _ _ (graphClass_eq.mp hb).2))

theorem compatible : SemiringOrder.Compatible (induced R) where
  refl x := by
    obtain ⟨G, rfl⟩ := exists_graph x
    exact induced_of_rel (hr.lower G G ⟨id, fun _ _ => id⟩)
  trans := by
    rintro x y z ⟨G, H, rfl, rfl, h⟩ ⟨A, B, ha, rfl, h'⟩
    exact induced_of_rel (hr.trans h (hr.trans (hr.lower _ _ (graphClass_eq.mp ha).1) h'))
  add := by
    rintro x y z ⟨G, H, rfl, rfl, h⟩
    obtain ⟨K, rfl⟩ := exists_graph z
    exact induced_of_rel (hr.sum K h)
  mul := by
    rintro x y z ⟨G, H, rfl, rfl, h⟩
    obtain ⟨K, rfl⟩ := exists_graph z
    exact induced_of_rel (hr.prod K h)
  zero x := by
    obtain ⟨G, rfl⟩ := exists_graph x
    exact induced_of_rel (hr.lower (edgeless 0) G
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩)
  lower x hx := by
    obtain ⟨G, rfl⟩ := exists_graph x
    have hg : 0 < G.n := by
      by_contra! hz
      have he : IsEmpty (Fin G.n) := by rw [Nat.eq_zero_of_le_zero hz]; infer_instance
      exact hx ((graphClass_eq (G := G) (H := edgeless 0)).mpr
        ⟨⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩,
          ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩)
    exact induced_of_rel (hr.lower (edgeless 1) G ⟨fun _ => ⟨0, hg⟩,
      fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim⟩)
  upper x := by
    obtain ⟨G, rfl⟩ := exists_graph x
    refine ⟨G.n, induced_of_rel (hr.lower G (edgeless G.n) ⟨id, ?_⟩)⟩
    intro i j hij he
    change i = j at he
    subst j
    exact hij (G.refl i)

theorem reflect_naturals (m n : ℕ) (h : induced R m n) : m ≤ n := by
  have he := (induced_iff hr (edgeless m) (edgeless n)).mp h
  have hle := fractionalHaemersMonotone _ _ (hr.upper _ _ he)
  rw [fractionalHaemersBound_edgeless, fractionalHaemersBound_edgeless] at hle
  exact_mod_cast hle

omit hr in
theorem spectralPoint_of_character (f : GraphClass →+* ℝ)
    (hf : ∀ a b, induced R a b → f a ≤ f b) : f ∘ graphClass ∈ asymptoticSpectrum R :=
  ⟨map_one f, fun G H => map_add f (graphClass G) (graphClass H),
    fun G H => map_mul f (graphClass G) (graphClass H), fun _ _ h => hf _ _ (induced_of_rel h)⟩

end GraphClass

end B0189

end
