module

public import B0172.Propeller.Optimality
public import B0172.Propeller.Reduction
public import B0172.Propeller.Restriction
public import B0172.Propeller.Attainment

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem sum_norm_moment_sq_lt_of_four_le
    (H : ∀ d c : ℕ, d + 1 = c → 4 ≤ c → ∀ B : Fin c → Set (EuclideanSpace ℝ (Fin d)),
      IsPartition B → (∀ i, stdGaussian (EuclideanSpace ℝ (Fin d)) (B i) ≠ 0) →
      (∀ B' : Fin c → Set (EuclideanSpace ℝ (Fin d)), IsPartition B' →
        ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2) →
      ∑ m, ‖moment (B m)‖ ^ 2 < 9 / (8 * π))
    (hn : 0 < n) {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      ∑ m, ‖moment (A' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2)
    (hF : 0 < ∑ m, ‖moment (A m)‖ ^ 2)
    (hc : 4 ≤ (Finset.univ.filter fun j ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) (A j) ≠ 0).card) :
    ∑ m, ‖moment (A m)‖ ^ 2 < 9 / (8 * π) := by
  set J := Finset.univ.filter fun j ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) (A j) ≠ 0 with hJ
  set W := Submodule.span ℝ (range fun i ↦ moment (A i)) with hW
  obtain ⟨B, hBp, hBγ, hBin, hBmax⟩ := exists_partition_of_mem_subspace hn hA hmax W
    fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  have hdim : Module.finrank ℝ W + 1 = J.card := finrank_span_moment_add_one hA hmax hF
  set σ : Fin J.card ↪ Fin k := (J.orderEmbOfFin rfl).toEmbedding with hσ
  have hσJ : ∀ j, σ j ∈ J := fun j ↦ J.orderEmbOfFin_mem rfl j
  have hnullB : ∀ i, (∀ j, σ j ≠ i) →
      stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) (B i) = 0 := by
    intro i hi
    rw [hBγ]
    by_contra h
    have hiJ : i ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    have hr : i ∈ range (J.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hiJ
    obtain ⟨j, hj⟩ := hr
    exact hi j hj
  have hFB : ∑ m, ‖moment (B m)‖ ^ 2 = ∑ m, ‖moment (A m)‖ ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hBin]
  have hcomp := sum_comp (A := B) σ hnullB
  have h := H _ _ hdim hc (fun j ↦ B (σ j)) (isPartition_comp hBp σ hnullB)
    (fun j ↦ (hBγ (σ j)).trans_ne (Finset.mem_filter.1 (hσJ j)).2) fun B' hB' ↦
      ((sum_extend σ (fun s ↦ ‖moment s‖ ^ 2) norm_moment_empty).symm.trans_le
        (hBmax _ (isPartition_extend hB' σ))).trans_eq hcomp.symm
  beta_reduce at h
  rw [hcomp, hFB] at h
  exact h

theorem exists_embedding_of_card_le_three (hk : 3 ≤ k)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hc : (Finset.univ.filter fun j ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) (A j) ≠ 0).card ≤ 3) :
    ∃ σ : Fin 3 ↪ Fin k,
      ∀ i, (∀ j, σ j ≠ i) → stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) = 0 := by
  obtain ⟨J, hJs, -, hJc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hc
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hk)
  refine ⟨(J.orderEmbOfFin hJc).toEmbedding, fun i hi ↦ ?_⟩
  by_contra h
  have hiJ : i ∈ J := hJs (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hr : i ∈ range (J.orderEmbOfFin hJc) := by
    rw [Finset.range_orderEmbOfFin]
    exact hiJ
  obtain ⟨j, hj⟩ := hr
  exact hi j hj

theorem propellerEquality_of_lt
    (H : ∀ d c : ℕ, d + 1 = c → 4 ≤ c → ∀ B : Fin c → Set (EuclideanSpace ℝ (Fin d)),
      IsPartition B → (∀ i, stdGaussian (EuclideanSpace ℝ (Fin d)) (B i) ≠ 0) →
      (∀ B' : Fin c → Set (EuclideanSpace ℝ (Fin d)), IsPartition B' →
        ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2) →
      ∑ m, ‖moment (B m)‖ ^ 2 < 9 / (8 * π)) :
    PropellerEquality := by
  intro n k A hA
  by_cases hk : k ≤ 3
  · exact propeller_equality_of_le_three hk hA
  push Not at hk
  have : NeZero k := ⟨by omega⟩
  have hC : (0 : ℝ) < 9 / (8 * π) := by positivity
  have hsmall : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      (∀ A'' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A'' →
        ∑ m, ‖moment (A'' m)‖ ^ 2 ≤ ∑ m, ‖moment (A' m)‖ ^ 2) →
      9 / (8 * π) ≤ ∑ m, ‖moment (A' m)‖ ^ 2 →
      (Finset.univ.filter fun j ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) (A' j) ≠ 0).card ≤ 3 := by
    intro A' hA' hmax' hge
    by_contra hc
    push Not at hc
    have hF' : 0 < ∑ m, ‖moment (A' m)‖ ^ 2 := hC.trans_le hge
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exfalso
        have h0 : ∀ s : Set (EuclideanSpace ℝ (Fin 0)), moment s = 0 :=
          fun s ↦ Subsingleton.elim _ _
        simp [h0] at hF'
      · exact h
    exact absurd hge (not_le.2 (sum_norm_moment_sq_lt_of_four_le H hn hA' hmax' hF' hc))
  obtain ⟨A₀, hA₀, hmax₀⟩ := exists_isMaximal_partition (n := n) (k := k)
  have hle₀ : ∑ m, ‖moment (A₀ m)‖ ^ 2 ≤ 9 / (8 * π) := by
    by_contra h
    push Not at h
    obtain ⟨σ, hσ⟩ := exists_embedding_of_card_le_three hk.le (hsmall A₀ hA₀ hmax₀ h.le)
    exact absurd (propeller_equality_of_three_nonnull hA₀ σ hσ).1 (not_le.2 h)
  refine ⟨(hmax₀ A hA).trans hle₀, fun hEq ↦ ?_⟩
  have hmaxA : ∀ A'' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A'' →
      ∑ m, ‖moment (A'' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2 := fun A'' h ↦ by
    rw [hEq]
    exact (hmax₀ A'' h).trans hle₀
  obtain ⟨σ, hσ⟩ := exists_embedding_of_card_le_three hk.le (hsmall A hA hmaxA hEq.ge)
  obtain ⟨hn2, u, v, hu, hv, huv, h⟩ := (propeller_equality_of_three_nonnull hA σ hσ).2 hEq
  exact ⟨hn2, u, v, σ, hu, hv, huv, h⟩

end B0172
