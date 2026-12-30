module

public import B0194.Rank.TracialSylvester
public import B0194.Rank.BisetLimit
public import B0194.Rank.ModelDescent

@[expose] public noncomputable section

namespace B0194.TracialRepresentation

open Filter Topology ContinuousLinearMap MonoidAlgebra
open scoped InnerProductSpace InnerProduct Classical

variable {F : Type*} [Group F] {X : TracialRepresentation F} {m n k s t : ℕ}

variable {G I : Type*} [Group G] {q : F →* G} {Y : I → TracialRepresentation F}
  {l : Filter I}

def column (X : TracialRepresentation F) (y : Fin m → MonoidAlgebra ℂ F) : X.Space m :=
  WithLp.toLp 2 fun j => lift ℂ _ F X.π (y j) X.ξ

theorem column_matrix (A : Mat (MonoidAlgebra ℂ F) m n) (j : Fin n) :
    X.column (A.col j) = X.operator A (PiLp.single 2 j X.ξ) := by
  refine PiLp.ext fun i => ?_
  rw [operator_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
    PiLp.single_eq_same]
  · rfl
  · intro k _ h
    simp [h]

theorem Approximates.pair (h : Approximates q Y l) (g t : F) :
    Tendsto (fun i => ⟪(Y i).π g (Y i).ξ, (Y i).π t (Y i).ξ⟫_ℂ) l
      (𝓝 (if q g = q t then 1 else 0)) := by
  have he := h.1 (g⁻¹ * t)
  simp only [character, map_mul, map_inv, inv_mul_eq_one, mul_apply_eq_comp] at he
  refine he.congr fun i => ?_
  rw [← adjoint_inner_right, (Y i).unitary]

section

local instance (r : ℕ) : DecidableEq (Fin r) := fun _ _ => Classical.propDecidable _

theorem Approximates.inner (h : Approximates q Y l) (j : Fin m)
    (x : MonoidAlgebra ℂ F) (y : Fin m → MonoidAlgebra ℂ F) :
    Tendsto (fun i => ⟪lift ℂ _ F (Y i).π x (Y i).ξ, (Y i).column y j⟫_ℂ) l
      (𝓝 ⟪markedColumn q (Pi.single j x), markedColumn q y⟫_ℂ) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [markedColumn_zero, tendsto_const_nhds]
  | add x z hx hz =>
    simpa only [map_add, add_apply, Pi.single_add, markedColumn_add, inner_add_left] using hx.add hz
  | single g a =>
    rw [markedColumn_single, lp.inner_single_left, markedColumn_apply, RCLike.inner_apply]
    simp only [column, PiLp.toLp_apply, lift_single]
    generalize y j = z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp [mapDomain_zero, tendsto_const_nhds]
    | add z w hz hw =>
      simpa only [map_add, add_apply, inner_add_right, mapDomain_add, coeff_add, Finsupp.add_apply,
        add_mul] using hz.add hw
    | single t b =>
      simp only [lift_single, _root_.smul_apply, inner_smul_left, inner_smul_right,
        mapDomain_single, coeff_single, Finsupp.single_apply]
      simpa [mul_assoc, mul_comm, mul_left_comm, eq_comm] using
        ((h.pair g t).const_mul b).const_mul (star a)

theorem Approximates.column_norm (h : Approximates q Y l) (y : Fin m → MonoidAlgebra ℂ F) :
    Tendsto (fun i => ‖(Y i).column y‖ ^ 2) l (𝓝 (‖markedColumn q y‖ ^ 2)) := by
  have he : ∑ j, markedColumn q (Pi.single j (y j)) = markedColumn q y := by
    have hs (s : Finset (Fin m)) :
        ∑ j ∈ s, markedColumn q (Pi.single j (y j)) =
          markedColumn q (∑ j ∈ s, Pi.single j (y j)) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, markedColumn_zero]
      | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, markedColumn_add]
    rw [hs, show ∑ j, Pi.single j (y j) = y by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]]
  have ht := tendsto_finsetSum Finset.univ fun j _ => h.inner j (y j) y
  rw [← sum_inner, he] at ht
  change Tendsto (fun i => ∑ j, ⟪(Y i).column y j, (Y i).column y j⟫_ℂ) _ _ at ht
  simp only [← PiLp.inner_apply] at ht
  simpa only [Function.comp_def, inner_self_eq_norm_sq] using
    (RCLike.continuous_re.tendsto _).comp ht

end

theorem Approximates.column_form (h : Approximates q Y l) (y : Fin m → MonoidAlgebra ℂ F)
    (j : Fin m) :
    Tendsto (fun i => projectionForm (PiLp.single 2 j (Y i).ξ) ((Y i).column y)) l
      (𝓝 (projectionForm (Biset.basisVector j) (markedColumn q y))) := by
  have he := h.inner j (single 1 1) y
  simp only [markedColumn_single, map_one, lift_single, one_smul] at he
  simp only [projectionForm, inner_single, Biset.basisVector]
  exact (((RCLike.continuous_re.tendsto _).comp he).const_mul 2).sub (h.column_norm y)

theorem Approximates.projection_bound [l.NeBot] (h : Approximates q Y l)
    (A : Mat (MonoidAlgebra ℂ F) m m) {b : ℝ}
    (ht : Tendsto (fun i => (Y i).rank A) l (𝓝 b)) : Biset.columnForm q A ≤ b := by
  have he := tendsto_finsetSum Finset.univ fun j _ => h.column_form (A.col j) j
  refine le_of_tendsto_of_tendsto' he ht fun i => Finset.sum_le_sum fun j _ => ?_
  rw [column_matrix]
  exact projectionForm_le _ _ _ (Submodule.le_topologicalClosure _ ⟨_, rfl⟩)

end B0194.TracialRepresentation
