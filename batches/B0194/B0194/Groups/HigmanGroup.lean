module

public import B0194.Groups.HigmanPresentation
public import B0194.Rank.StrongAtiyah

@[expose] public noncomputable section

namespace B0194

open Monoid AmalgamatedProduct BaumslagSolitar

theorem BaumslagSolitar.cycleHom_ext {n : ℕ} {G : Type*} [Group G] {f g : Cycle n →* G}
    (h : ∀ i, f (vertex n i) = g (vertex n i)) : f = g := by
  let j := factor (edgeMap n)
  have he (b : Bool) : f (j b (endpoint n false)) = g (j b (endpoint n false)) := by
    cases b
    · exact h 0
    exact h 2
  have hm (b : Bool) : f (j b (middle n)) = g (j b (middle n)) := by
    cases b
    · exact h 1
    exact h 3
  apply PushoutI.hom_ext_nonempty
  intro b
  apply PushoutI.hom_ext_nonempty
  intro c
  apply PresentedGroup.ext
  intro d
  cases c <;> cases d
  · exact he b
  · exact hm b
  · change f (j b (factor (cyclicMap n) true (stable n))) =
      g (j b (factor (cyclicMap n) true (stable n)))
    rw [middle_eq]
    exact hm b
  change f (factor (edgeMap n) b (endpoint n true)) = g (factor (edgeMap n) b (endpoint n true))
  rw [endpoint_eq]
  exact he (!b)

namespace HigmanGroup

def generator (i : Fin 4) : HigmanGroup := PresentedGroup.of i

theorem relation (i : Fin 4) :
    (generator i)⁻¹ * generator (i + 1) * generator i = generator (i + 1) ^ 2 := by
  have h := PresentedGroup.one_of_mem (rels := higmanRelators) ⟨i, rfl⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_pow, map_inv, inv_pow] at h
  exact mul_inv_eq_one.mp h

def toCycle : HigmanGroup →* Cycle 2 :=
  PresentedGroup.toGroup (f := vertex 2) (by
    rintro _ ⟨i, rfl⟩
    rw [map_mul, map_mul, map_mul, map_inv, map_pow, map_inv,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, vertex_relation, inv_pow,
      mul_inv_cancel])

theorem toCycle_generator (i : Fin 4) : toCycle (generator i) = vertex 2 i :=
  PresentedGroup.toGroup.of _

def fromCycle : Cycle 2 →* HigmanGroup :=
  cycleHom (a := generator 0) (b := generator 1) (c := generator 2) (d := generator 3)
    (relation 0) (relation 1) (relation 2) (relation 3)

theorem fromCycle_vertex (i : Fin 4) : fromCycle (vertex 2 i) = generator i := by
  unfold fromCycle
  rw [cycleHom_vertex]
  fin_cases i <;> rfl

def equivCycle : HigmanGroup ≃* Cycle 2 := by
  refine MonoidHom.toMulEquiv toCycle fromCycle ?_ ?_
  · apply PresentedGroup.ext
    intro i
    change fromCycle (toCycle (generator i)) = generator i
    rw [toCycle_generator, fromCycle_vertex]
  refine cycleHom_ext (n := 2) (G := BaumslagSolitar.Cycle 2)
    (f := toCycle.comp fromCycle) (g := MonoidHom.id (BaumslagSolitar.Cycle 2)) ?_
  intro i
  change toCycle (fromCycle (vertex 2 i)) = vertex 2 i
  rw [fromCycle_vertex, toCycle_generator]

theorem classT : ClassT HigmanGroup :=
  classT_isoClosed _ _ equivCycle.symm (cycle_classT (n := 2) (by decide)).1

theorem torsionFree : IsTorsionFree HigmanGroup :=
  isTorsionFree_isoClosed _ _ equivCycle.symm (cycle_classT (n := 2) (by decide)).2

theorem integralRanks : IntegralRanks HigmanGroup := by
  have hd : CommonMultiple HigmanGroup 1 := by
    refine ⟨zero_lt_one, fun L h => ?_⟩
    have e (x : L) : x = 1 := isTorsionFree_subgroup L torsionFree x (isOfFinOrder_of_finite x)
    have : Subsingleton L := ⟨fun x y => (e x).trans (e y).symm⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
  intro m n A
  simpa using classT.denominator hd m n A

end HigmanGroup

end B0194
