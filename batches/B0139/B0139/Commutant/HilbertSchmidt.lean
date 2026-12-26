module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

@[expose] public section

namespace B0139

open Module Finset LinearMap
open scoped ComplexConjugate

section General

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

omit [FiniteDimensional ℂ E] in
theorem sum_norm_sq_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (x : E) :
    ∑ i, ‖inner ℂ (b i) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := b.repr.norm_map x
  rw [EuclideanSpace.norm_eq] at h
  simp only [OrthonormalBasis.repr_apply_apply] at h
  rw [← h, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem sum_norm_sq_apply_eq_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℂ E) (f : OrthonormalBasis κ ℂ F) (T : E →ₗ[ℂ] F) :
    ∑ i, ‖T (e i)‖ ^ 2 = ∑ k, ‖adjoint T (f k)‖ ^ 2 := by
  calc ∑ i, ‖T (e i)‖ ^ 2 = ∑ i, ∑ k, ‖inner ℂ (f k) (T (e i))‖ ^ 2 := by
        simp_rw [sum_norm_sq_inner f]
    _ = ∑ k, ∑ i, ‖inner ℂ (e i) (adjoint T (f k))‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        rw [← LinearMap.adjoint_inner_left, norm_inner_symm]
    _ = ∑ k, ‖adjoint T (f k)‖ ^ 2 := by simp_rw [sum_norm_sq_inner e]

noncomputable def hilbertSchmidtNormSq (T : E →ₗ[ℂ] F) : ℝ :=
  ∑ i, ‖T (stdOrthonormalBasis ℂ E i)‖ ^ 2

theorem hilbertSchmidtNormSq_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (T : E →ₗ[ℂ] F) : hilbertSchmidtNormSq T = ∑ i, ‖T (b i)‖ ^ 2 := by
  rw [hilbertSchmidtNormSq, sum_norm_sq_apply_eq_adjoint _ (stdOrthonormalBasis ℂ F),
    sum_norm_sq_apply_eq_adjoint b (stdOrthonormalBasis ℂ F)]

omit [FiniteDimensional ℂ F] in
theorem hilbertSchmidtNormSq_nonneg (T : E →ₗ[ℂ] F) : 0 ≤ hilbertSchmidtNormSq T :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem hilbertSchmidtNormSq_adjoint (T : E →ₗ[ℂ] F) :
    hilbertSchmidtNormSq (adjoint T) = hilbertSchmidtNormSq T := by
  rw [hilbertSchmidtNormSq, hilbertSchmidtNormSq,
    sum_norm_sq_apply_eq_adjoint (stdOrthonormalBasis ℂ E) (stdOrthonormalBasis ℂ F) T]

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
theorem hilbertSchmidtNormSq_comp_le_left (A : F →ₗ[ℂ] G) (hA : ∀ v, ‖A v‖ ≤ ‖v‖)
    (T : E →ₗ[ℂ] F) : hilbertSchmidtNormSq (A ∘ₗ T) ≤ hilbertSchmidtNormSq T := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := hA (T (stdOrthonormalBasis ℂ E i))
  simp only [LinearMap.comp_apply]
  gcongr

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
theorem hilbertSchmidtNormSq_comp_left (A : F →ₗ[ℂ] G) (hA : ∀ v, ‖A v‖ = ‖v‖)
    (T : E →ₗ[ℂ] F) : hilbertSchmidtNormSq (A ∘ₗ T) = hilbertSchmidtNormSq T := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.comp_apply, hA]

theorem hilbertSchmidtNormSq_comp_le_right (A : G →ₗ[ℂ] E) (hA : ∀ v, ‖adjoint A v‖ ≤ ‖v‖)
    (T : E →ₗ[ℂ] F) : hilbertSchmidtNormSq (T ∘ₗ A) ≤ hilbertSchmidtNormSq T := by
  rw [← hilbertSchmidtNormSq_adjoint (T ∘ₗ A), LinearMap.adjoint_comp,
    ← hilbertSchmidtNormSq_adjoint T]
  exact hilbertSchmidtNormSq_comp_le_left _ hA _

theorem hilbertSchmidtNormSq_comp_isometryEquiv (A : E ≃ₗᵢ[ℂ] E) (T : E →ₗ[ℂ] F) :
    hilbertSchmidtNormSq (T ∘ₗ A.toLinearEquiv.toLinearMap) = hilbertSchmidtNormSq T := by
  rw [hilbertSchmidtNormSq_eq_sum ((stdOrthonormalBasis ℂ E).map A.symm),
    hilbertSchmidtNormSq_eq_sum (stdOrthonormalBasis ℂ E)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [OrthonormalBasis.map_apply]

omit [FiniteDimensional ℂ F] in
theorem hilbertSchmidtNormSq_neg (T : E →ₗ[ℂ] F) :
    hilbertSchmidtNormSq (-T) = hilbertSchmidtNormSq T := by
  simp [hilbertSchmidtNormSq]

omit [FiniteDimensional ℂ F] in
theorem hilbertSchmidtNormSq_sub_comm (S T : E →ₗ[ℂ] F) :
    hilbertSchmidtNormSq (S - T) = hilbertSchmidtNormSq (T - S) := by
  rw [← neg_sub, hilbertSchmidtNormSq_neg]

noncomputable def hilbertSchmidtInner (S T : E →ₗ[ℂ] F) : ℂ :=
  ∑ i, inner ℂ (S (stdOrthonormalBasis ℂ E i)) (T (stdOrthonormalBasis ℂ E i))

theorem sum_inner_apply_eq_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℂ E) (f : OrthonormalBasis κ ℂ F) (S T : E →ₗ[ℂ] F) :
    ∑ i, inner ℂ (S (e i)) (T (e i)) = ∑ k, inner ℂ (adjoint T (f k)) (adjoint S (f k)) := by
  calc ∑ i, inner ℂ (S (e i)) (T (e i))
      = ∑ i, ∑ k, inner ℂ (S (e i)) (f k) * inner ℂ (f k) (T (e i)) := by
        simp_rw [f.sum_inner_mul_inner]
    _ = ∑ k, ∑ i, inner ℂ (adjoint T (f k)) (e i) * inner ℂ (e i) (adjoint S (f k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        rw [← LinearMap.adjoint_inner_right S (e i) (f k),
          ← LinearMap.adjoint_inner_left T (e i) (f k), mul_comm]
    _ = ∑ k, inner ℂ (adjoint T (f k)) (adjoint S (f k)) := by
        simp_rw [e.sum_inner_mul_inner]

theorem hilbertSchmidtInner_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (S T : E →ₗ[ℂ] F) : hilbertSchmidtInner S T = ∑ i, inner ℂ (S (b i)) (T (b i)) := by
  rw [hilbertSchmidtInner, sum_inner_apply_eq_adjoint _ (stdOrthonormalBasis ℂ F),
    sum_inner_apply_eq_adjoint b (stdOrthonormalBasis ℂ F)]

theorem hilbertSchmidtInner_adjoint (S T : E →ₗ[ℂ] F) :
    hilbertSchmidtInner (adjoint T) (adjoint S) = hilbertSchmidtInner S T := by
  simp only [hilbertSchmidtInner]
  exact (sum_inner_apply_eq_adjoint _ (stdOrthonormalBasis ℂ F) S T).symm

theorem hilbertSchmidtInner_comp_left (A : F →ₗ[ℂ] G) (S : E →ₗ[ℂ] F) (T : E →ₗ[ℂ] G) :
    hilbertSchmidtInner (A ∘ₗ S) T = hilbertSchmidtInner S (adjoint A ∘ₗ T) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_right]

omit [FiniteDimensional ℂ F] in
theorem hilbertSchmidtInner_self (T : E →ₗ[ℂ] F) :
    hilbertSchmidtInner T T = (hilbertSchmidtNormSq T : ℂ) := by
  simp only [hilbertSchmidtInner, hilbertSchmidtNormSq, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

omit [FiniteDimensional ℂ F] in
theorem hilbertSchmidtInner_sub_right (S T T' : E →ₗ[ℂ] F) :
    hilbertSchmidtInner S (T - T') = hilbertSchmidtInner S T - hilbertSchmidtInner S T' := by
  simp only [hilbertSchmidtInner, LinearMap.sub_apply, inner_sub_right, Finset.sum_sub_distrib]

omit [FiniteDimensional ℂ F] in
theorem hilbertSchmidtInner_add_right (S T T' : E →ₗ[ℂ] F) :
    hilbertSchmidtInner S (T + T') = hilbertSchmidtInner S T + hilbertSchmidtInner S T' := by
  simp only [hilbertSchmidtInner, LinearMap.add_apply, inner_add_right, Finset.sum_add_distrib]

omit [FiniteDimensional ℂ F] in
theorem hilbertSchmidtInner_smul_right (S T : E →ₗ[ℂ] F) (c : ℂ) :
    hilbertSchmidtInner S (c • T) = c * hilbertSchmidtInner S T := by
  simp only [hilbertSchmidtInner, LinearMap.smul_apply, inner_smul_right, Finset.mul_sum]

omit [FiniteDimensional ℂ F] in
theorem hilbertSchmidtInner_conj (S T : E →ₗ[ℂ] F) :
    conj (hilbertSchmidtInner S T) = hilbertSchmidtInner T S := by
  simp only [hilbertSchmidtInner, map_sum, inner_conj_symm]

omit [FiniteDimensional ℂ F] in
theorem hilbertSchmidtNormSq_sub (S T : E →ₗ[ℂ] F) :
    hilbertSchmidtNormSq (S - T) = hilbertSchmidtNormSq S + hilbertSchmidtNormSq T -
      2 * (hilbertSchmidtInner S T).re := by
  have h : ∀ i, ‖(S - T) (stdOrthonormalBasis ℂ E i)‖ ^ 2 =
      ‖S (stdOrthonormalBasis ℂ E i)‖ ^ 2 + ‖T (stdOrthonormalBasis ℂ E i)‖ ^ 2 -
        2 * (inner ℂ (S (stdOrthonormalBasis ℂ E i)) (T (stdOrthonormalBasis ℂ E i))).re := by
    intro i
    rw [LinearMap.sub_apply, @norm_sub_sq ℂ]
    simp only [RCLike.re_to_complex]
    ring
  simp only [hilbertSchmidtNormSq, hilbertSchmidtInner, h, Complex.re_sum, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

omit [FiniteDimensional ℂ F] in
theorem hilbertSchmidtNormSq_add (S T : E →ₗ[ℂ] F) :
    hilbertSchmidtNormSq (S + T) = hilbertSchmidtNormSq S + hilbertSchmidtNormSq T +
      2 * (hilbertSchmidtInner S T).re := by
  have h := hilbertSchmidtNormSq_sub S (-T)
  rw [sub_neg_eq_add, hilbertSchmidtNormSq_neg] at h
  rw [h]
  have : hilbertSchmidtInner S (-T) = -hilbertSchmidtInner S T := by
    simp only [hilbertSchmidtInner, LinearMap.neg_apply, inner_neg_right, Finset.sum_neg_distrib]
  rw [this, Complex.neg_re]
  ring

end General

section Trace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem hilbertSchmidtInner_id_comp (A B : V →ₗ[ℂ] V) :
    hilbertSchmidtInner LinearMap.id (A ∘ₗ B) = hilbertSchmidtInner (adjoint A) B := by
  have h := hilbertSchmidtInner_comp_left (adjoint A) LinearMap.id B
  rw [LinearMap.comp_id, LinearMap.adjoint_adjoint] at h
  exact h.symm

theorem hilbertSchmidtInner_id_comp_comm (A B : V →ₗ[ℂ] V) :
    hilbertSchmidtInner LinearMap.id (A ∘ₗ B) = hilbertSchmidtInner LinearMap.id (B ∘ₗ A) := by
  rw [hilbertSchmidtInner_id_comp, hilbertSchmidtInner_id_comp,
    ← hilbertSchmidtInner_adjoint (adjoint A) B, LinearMap.adjoint_adjoint]

end Trace

section Endomorphisms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

noncomputable def hilbertSchmidtEmbedding :
    (V →ₗ[ℂ] V) →ₗ[ℂ] PiLp 2 (fun _ : Fin (finrank ℂ V) => V) :=
  (WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ V) → V)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun i => LinearMap.applyₗ (stdOrthonormalBasis ℂ V i)

theorem hilbertSchmidtEmbedding_apply (T : V →ₗ[ℂ] V) (i : Fin (finrank ℂ V)) :
    hilbertSchmidtEmbedding T i = T (stdOrthonormalBasis ℂ V i) := rfl

theorem norm_hilbertSchmidtEmbedding_sq (T : V →ₗ[ℂ] V) :
    ‖hilbertSchmidtEmbedding T‖ ^ 2 = hilbertSchmidtNormSq T := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem inner_hilbertSchmidtEmbedding (S T : V →ₗ[ℂ] V) :
    inner ℂ (hilbertSchmidtEmbedding S) (hilbertSchmidtEmbedding T) =
      ∑ i, inner ℂ (S (stdOrthonormalBasis ℂ V i)) (T (stdOrthonormalBasis ℂ V i)) := by
  rw [PiLp.inner_apply]
  rfl

theorem hilbertSchmidtNormSq_eq_inner (T : V →ₗ[ℂ] V) :
    (hilbertSchmidtNormSq T : ℂ) =
      inner ℂ (hilbertSchmidtEmbedding T) (hilbertSchmidtEmbedding T) := by
  rw [inner_self_eq_norm_sq_to_K, ← norm_hilbertSchmidtEmbedding_sq]
  push_cast
  rfl

theorem exists_inner_sub_eq_zero (C : Submodule ℂ (V →ₗ[ℂ] V)) (T : V →ₗ[ℂ] V) :
    ∃ Z ∈ C, ∀ X ∈ C,
      inner ℂ (hilbertSchmidtEmbedding X) (hilbertSchmidtEmbedding (T - Z)) = 0 := by
  set C' := C.map (hilbertSchmidtEmbedding (V := V))
  obtain ⟨Z, hZ, hZe⟩ := Submodule.mem_map.1 (C'.starProjection_apply_mem
    (hilbertSchmidtEmbedding T))
  refine ⟨Z, hZ, fun X hX => ?_⟩
  rw [map_sub, hZe]
  have h := C'.starProjection_inner_eq_zero (hilbertSchmidtEmbedding T)
    (hilbertSchmidtEmbedding X) (Submodule.mem_map_of_mem hX)
  rw [inner_eq_zero_symm]
  exact h

theorem hilbertSchmidtNormSq_add_of_inner_eq_zero (S T : V →ₗ[ℂ] V)
    (h : inner ℂ (hilbertSchmidtEmbedding S) (hilbertSchmidtEmbedding T) = 0) :
    hilbertSchmidtNormSq (S + T) = hilbertSchmidtNormSq S + hilbertSchmidtNormSq T := by
  rw [← norm_hilbertSchmidtEmbedding_sq, ← norm_hilbertSchmidtEmbedding_sq,
    ← norm_hilbertSchmidtEmbedding_sq, map_add]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h

end Endomorphisms

end B0139
