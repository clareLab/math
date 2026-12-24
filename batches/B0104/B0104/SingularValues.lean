module

public import B0104.Selection
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

namespace B0104

open Finset Module
open scoped Classical

theorem sum_sq_singularValues_le {I J : Type*} [Fintype I] [Fintype J] (W : Matrix I J ℝ)
    (k : ℕ) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ J), finrank ℝ V ≤ k ∧
      ∑ l ∈ range k, (Matrix.toEuclideanLin W).singularValues l ^ 2 ≤
        ∑ i, ‖V.starProjection (WithLp.toLp 2 (W i))‖ ^ 2 := by
  set T := Matrix.toEuclideanLin W with hTdef
  set n := finrank ℝ (EuclideanSpace ℝ J) with hn
  have hT := T.isSymmetric_adjoint_comp_self
  set b := hT.eigenvectorBasis (rfl : finrank ℝ (EuclideanSpace ℝ J) = n) with hb
  set ev := hT.eigenvalues (rfl : finrank ℝ (EuclideanSpace ℝ J) = n) with hev
  set S : Finset (Fin n) := univ.filter (fun l => (l : ℕ) < k) with hS
  set V : Submodule ℝ (EuclideanSpace ℝ J) := Submodule.span ℝ (S.image b) with hV
  refine ⟨V, ?_, ?_⟩
  · have h1 : finrank ℝ V ≤ (S.image b).card := finrank_span_finset_le_card (S.image b)
    have h2 : (S.image b).card ≤ S.card := card_image_le
    have h3 : S.card ≤ (range k).card := by
      apply Finset.card_le_card_of_injOn Fin.val
      · intro l hl
        simpa [hS] using hl
      · intro a _ c _ h
        exact Fin.ext h
    rw [card_range] at h3
    omega
  have hmem : ∀ l ∈ S, b l ∈ V := fun l hl =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem b hl))
  have hnormT : ∀ l, ‖T (b l)‖ ^ 2 = ev l := by
    intro l
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right]
    have happ := hT.apply_eigenvectorBasis (rfl : finrank ℝ (EuclideanSpace ℝ J) = n) l
    rw [LinearMap.comp_apply] at happ
    rw [happ, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 l]
    simp [hev]
  have hTrow : ∀ (v : EuclideanSpace ℝ J), ‖T v‖ ^ 2 =
      ∑ i, inner ℝ v (WithLp.toLp 2 (W i) : EuclideanSpace ℝ J) ^ 2 := by
    intro v
    rw [norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_eq_sum]
    have hTv : T v i = ∑ j, W i j * v j := rfl
    rw [hTv]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hbessel : ∀ x : EuclideanSpace ℝ J,
      ∑ l ∈ S, inner ℝ (b l) x ^ 2 ≤ ‖V.starProjection x‖ ^ 2 := by
    intro x
    have h : ∑ l ∈ S, ‖inner ℝ (b l) (V.starProjection x)‖ ^ 2 ≤ ‖V.starProjection x‖ ^ 2 :=
      Orthonormal.sum_inner_products_le _ b.orthonormal
    have heq : ∀ l ∈ S, inner ℝ (b l) (V.starProjection x) = inner ℝ (b l) x := by
      intro l hl
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (hmem l hl)]
    calc ∑ l ∈ S, inner ℝ (b l) x ^ 2
        = ∑ l ∈ S, ‖inner ℝ (b l) (V.starProjection x)‖ ^ 2 :=
          Finset.sum_congr rfl fun l hl => by rw [heq l hl, Real.norm_eq_abs, sq_abs]
      _ ≤ ‖V.starProjection x‖ ^ 2 := h
  have hsv : ∑ l ∈ range k, T.singularValues l ^ 2 = ∑ l ∈ S, ev l := by
    have e1 : ∑ l ∈ range k, T.singularValues l ^ 2 =
        ∑ l ∈ range k, if l ∈ range n then T.singularValues l ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with h
      · rfl
      · rw [mem_range, not_lt] at h
        simp [T.singularValues_of_finrank_le h]
    have e2 : ∑ l ∈ S, ev l = ∑ l ∈ range n, if l ∈ range k then T.singularValues l ^ 2 else 0 := by
      rw [hS, Finset.sum_filter]
      rw [← Fin.sum_univ_eq_sum_range (fun l => if l ∈ range k then T.singularValues l ^ 2 else 0)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [T.sq_singularValues_fin (rfl : finrank ℝ (EuclideanSpace ℝ J) = n) l]
      simp [hev, mem_range]
    rw [e1, e2, Finset.sum_ite_mem, Finset.sum_ite_mem, inter_comm]
  rw [hsv]
  calc ∑ l ∈ S, ev l = ∑ l ∈ S, ∑ i, inner ℝ (b l) (WithLp.toLp 2 (W i) : EuclideanSpace ℝ J) ^ 2 :=
        Finset.sum_congr rfl fun l _ => by rw [← hnormT l, hTrow]
    _ = ∑ i, ∑ l ∈ S, inner ℝ (b l) (WithLp.toLp 2 (W i) : EuclideanSpace ℝ J) ^ 2 :=
        Finset.sum_comm
    _ ≤ ∑ i, ‖V.starProjection (WithLp.toLp 2 (W i))‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hbessel _

theorem singularValueCoverage {I J : Type*} [Fintype I] [Fintype J] (W : Matrix I J ℝ)
    (k : ℕ) :
    ∃ B : Finset J, B.card ≤ k ∧
      ∑ l ∈ range k, (Matrix.toEuclideanLin W).singularValues l ^ 2 ≤
        ∑ i ∈ univ.filter (fun i => ∃ j ∈ B, W i j ≠ 0), ∑ j, W i j ^ 2 := by
  obtain ⟨V, hV, hsum⟩ := sum_sq_singularValues_le W k
  obtain ⟨B, hB, hcov⟩ := projectedMassBound W V
  exact ⟨B, hB.trans hV, hsum.trans hcov⟩

end B0104
