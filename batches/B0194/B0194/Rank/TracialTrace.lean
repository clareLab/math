module

public import B0194.Rank.TracialOperator

@[expose] public noncomputable section

namespace B0194.TracialRepresentation

open Filter Topology ContinuousLinearMap MonoidAlgebra
open scoped InnerProductSpace InnerProduct Classical

variable {F : Type*} [Group F] {X : TracialRepresentation F} {m n k s t : ℕ}

theorem inner_single (j : Fin n) (x : X.E) (y : X.Space n) :
    ⟪PiLp.single 2 j x, y⟫_ℂ = ⟪x, y j⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [PiLp.single_eq_same]
  · intro i _ h
    simp [h]

def coordinate (X : TracialRepresentation F) (i : Fin m) : X.E →L[ℂ] X.Space m :=
  (PiLp.proj 2 (fun _ : Fin m => X.E) i : X.Space m →L[ℂ] X.E)†

theorem coordinate_apply (i : Fin m) (x : X.E) :
    X.coordinate i x = PiLp.single 2 i x := by
  refine ext_inner_right ℂ fun y => ?_
  rw [coordinate, adjoint_inner_left, inner_single]
  rfl

theorem coordinate_sum (x : X.Space n) : ∑ j, X.coordinate j (x j) = x := by
  refine ext_inner_right ℂ fun y => ?_
  rw [sum_inner]
  simp only [coordinate_apply, inner_single]
  exact (PiLp.inner_apply x y).symm

def entry (T : X.Space n →L[ℂ] X.Space m) (i : Fin m) (j : Fin n) : X.E →L[ℂ] X.E :=
  (PiLp.proj 2 _ i).comp (T.comp (X.coordinate j))

theorem equivariant_entry {T : X.Space n →L[ℂ] X.Space m} (h : Equivariant T)
    (i : Fin m) (j : Fin n) (a) (ha : a ∈ X.S) (x : X.E) :
    entry T i j (a x) = a (entry T i j x) := by
  have he : X.coordinate j (a x) = diagonal n a (X.coordinate j x) := by
    refine PiLp.ext fun l => ?_
    by_cases hl : l = j <;> simp [coordinate_apply, diagonal_apply, hl]
  change T (X.coordinate j (a x)) i = a (T (X.coordinate j x) i)
  rw [he, h a ha, diagonal_apply]

def trace (T : X.Space m →L[ℂ] X.Space m) : ℂ :=
  ∑ i, ⟪PiLp.single 2 i X.ξ, T (PiLp.single 2 i X.ξ)⟫_ℂ

theorem trace_comp (T : X.Space n →L[ℂ] X.Space m) (U : X.Space m →L[ℂ] X.Space n) :
    trace (T.comp U) = ∑ i, ∑ j, ⟪X.ξ, entry T i j (entry U j i X.ξ)⟫_ℂ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_apply, ← coordinate_apply, ← coordinate_sum (U _), map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coordinate_apply i, inner_single]
  simp only [entry, comp_apply, coordinate_apply]
  rfl

theorem trace_comm {T : X.Space n →L[ℂ] X.Space m} {U : X.Space m →L[ℂ] X.Space n}
    (h : Equivariant T) (g : Equivariant U) : trace (T.comp U) = trace (U.comp T) := by
  rw [trace_comp, trace_comp, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    X.tracial _ _ (equivariant_entry h i j) (equivariant_entry g j i)

end B0194.TracialRepresentation
