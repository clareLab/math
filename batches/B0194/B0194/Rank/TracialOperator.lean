module

public import B0194.Lemmas
public import B0194.Rank.Sylvester

@[expose] public noncomputable section

namespace B0194.TracialRepresentation

open Filter Topology ContinuousLinearMap MonoidAlgebra
open scoped InnerProductSpace InnerProduct Classical

variable {F : Type*} [Group F] {X : TracialRepresentation F} {m n k s t : ℕ}

def diagonal (n : ℕ) (a : X.E →L[ℂ] X.E) : X.Space n →L[ℂ] X.Space n where
  toFun x := WithLp.toLp 2 fun i => a (x i)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
  cont := (PiLp.continuous_toLp _ _).comp (continuous_pi fun i =>
    a.continuous.comp (PiLp.continuous_apply _ _ _))

theorem diagonal_apply (a : X.E →L[ℂ] X.E) (x : X.Space n) (i : Fin n) :
    diagonal n a x i = a (x i) := rfl

theorem inner_diagonal (a : X.E →L[ℂ] X.E) (x y : X.Space n) :
    ⟪diagonal n a x, y⟫_ℂ = ⟪x, diagonal n (a†) y⟫_ℂ := by
  simp only [PiLp.inner_apply, diagonal_apply, adjoint_inner_right]

def Equivariant (T : X.Space n →L[ℂ] X.Space m) : Prop :=
  ∀ a ∈ X.S, ∀ x, T (diagonal n a x) = diagonal m a (T x)

theorem Equivariant.comp {T : X.Space n →L[ℂ] X.Space m} {U : X.Space k →L[ℂ] X.Space n}
    (h : Equivariant T) (g : Equivariant U) : Equivariant (T.comp U) := by
  intro a ha x
  rw [comp_apply, g a ha, h a ha, comp_apply]

theorem Equivariant.adjoint {T : X.Space n →L[ℂ] X.Space m} (h : Equivariant T) :
    Equivariant (T†) := by
  intro a ha x
  refine ext_inner_right ℂ fun y => ?_
  rw [adjoint_inner_left, inner_diagonal, inner_diagonal, adjoint_inner_left,
    h _ (X.adjoint_mem a ha)]

theorem Equivariant.inverse {T : X.Space n →L[ℂ] X.Space m} (h : Equivariant T)
    {ε : ℝ} (he : 0 < ε) :
    Equivariant ((gramEquiv T he).symm : X.Space n →L[ℂ] X.Space n) := by
  intro a ha x
  apply (gramEquiv T he).injective
  change gramShift T ε ((gramEquiv T he).symm _) =
    gramShift T ε (diagonal n a ((gramEquiv T he).symm x))
  rw [gramShift_gramEquiv_symm, gramShift_apply, h a ha, h.adjoint a ha, ← map_smul,
    ← map_add, ← gramShift_apply, gramShift_gramEquiv_symm]

theorem Equivariant.projection {T : X.Space n →L[ℂ] X.Space m} (h : Equivariant T) :
    Equivariant T.range.topologicalClosure.starProjection := by
  have hi (a) (ha : a ∈ X.S) (y) (hy : y ∈ T.range.topologicalClosure) :
      diagonal m a y ∈ T.range.topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hy ⊢
    refine map_mem_closure (diagonal m a).continuous hy ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, h a ha x⟩
  intro a ha x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hi _ ha _ (Submodule.starProjection_apply_mem _ _)
  · intro y hy
    rw [← map_sub, inner_diagonal]
    exact Submodule.starProjection_inner_eq_zero _ _ (hi _ (X.adjoint_mem a ha) _ hy)

theorem lift_commute (a) (ha : a ∈ X.S) (b : MonoidAlgebra ℂ F) (x : X.E) :
    lift ℂ _ F X.π b (a x) = a (lift ℂ _ F X.π b x) := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc => simp only [map_add, add_apply, hb, hc]
  | single g c =>
    rw [lift_single]
    change c • X.π g (a x) = a (c • X.π g x)
    rw [map_smul, X.commute g a ha]

theorem operator_apply (A : Mat (MonoidAlgebra ℂ F) m n) (x : X.Space n) (i : Fin m) :
    X.operator A x i = ∑ j, lift ℂ _ F X.π (A i j) (x j) := rfl

theorem operator_equivariant (A : Mat (MonoidAlgebra ℂ F) m n) :
    Equivariant (X.operator A) := by
  intro a ha x
  apply PiLp.ext
  intro i
  simp only [operator_apply, diagonal_apply, map_sum, lift_commute a ha]

theorem operator_mul (A : Mat (MonoidAlgebra ℂ F) m n)
    (B : Mat (MonoidAlgebra ℂ F) n k) :
    X.operator (A * B) = (X.operator A).comp (X.operator B) := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  simp only [comp_apply, operator_apply, Matrix.mul_apply, map_sum, sum_apply, map_mul,
    mul_apply_eq_comp]
  exact Finset.sum_comm

end B0194.TracialRepresentation
