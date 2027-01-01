module

public import B0184.Bound.Final

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P) [Nonempty A] {δ : ℝ}

theorem weighted_bound (hP : IsLaw P) (hδ : 0 < δ)
    (hD : ∀ i, ∑ e ∈ incidentCells P i, P e ≤ δ) (c d : ℕ) :
    ∑ e ∈ offDiagonal P, P e * min (vertexRef r e.1 c d) (vertexRef r e.2 c d) ≤
      δ * (∑ i, vertexRef r i c d + ∑ e ∈ offDiagonal P, cellRef r e c d - refMax r c d) := by
  obtain ⟨i₀, _, hi₀⟩ := exists_max_image univ (fun i => vertexRef r i c d) univ_nonempty
  have hm := refMax_le_sum r hP c d i₀ (fun i => hi₀ i (mem_univ i))
  let v : A × A → A := fun e => if e.1 = i₀ then e.2 else e.1
  have hv : ∀ e ∈ offDiagonal P, v e ∈ univ.erase i₀ := by
    intro e he
    have hn := (mem_offDiagonal.mp he).1
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    unfold v
    split_ifs with h
    · exact fun h' => hn (h.trans h'.symm)
    · exact h
  calc
    _ ≤ ∑ e ∈ offDiagonal P, P e * vertexRef r (v e) c d := by
      refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hP.1 _)
      unfold v
      split_ifs
      · exact min_le_right _ _
      · exact min_le_left _ _
    _ = ∑ i ∈ univ.erase i₀, ∑ e ∈ (offDiagonal P).filter (fun e => v e = i),
        P e * vertexRef r (v e) c d := (sum_fiberwise_of_maps_to hv _).symm
    _ ≤ ∑ i ∈ univ.erase i₀, δ * vertexRef r i c d := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_congr rfl fun e he => by rw [(mem_filter.mp he).2], ← sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hD i)) (vertexRef_nonneg r hP i c d)
      apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hP.1 e)
      intro e he
      obtain ⟨hee, rfl⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨hee, ?_⟩
      unfold v
      split_ifs <;> simp
    _ ≤ _ := by
      rw [← mul_sum, sum_erase_eq_sub (mem_univ i₀)]
      exact mul_le_mul_of_nonneg_left (by linarith) hδ.le

theorem sum_weighted_overlap_le (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) (hδ : 0 < δ)
    (hD : ∀ i, ∑ e ∈ incidentCells P i, P e ≤ δ) :
    ∑ e ∈ offDiagonal P, P e * edgeOverlap r e ≤ δ * (∑ i, incidentMass P i +
      ∑ e ∈ offDiagonal P, P e -
        ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, refMax r c d) := by
  simp only [edgeOverlap, mul_sum]
  rw [show ∑ e ∈ offDiagonal P, ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D,
      P e * min (vertexRef r e.1 c d) (vertexRef r e.2 c d) =
      ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, ∑ e ∈ offDiagonal P,
      P e * min (vertexRef r e.1 c d) (vertexRef r e.2 c d) from
    sum_comm.trans (sum_congr rfl fun c _ => sum_comm)]
  calc ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, ∑ e ∈ offDiagonal P,
        P e * min (vertexRef r e.1 c d) (vertexRef r e.2 c d)
      ≤ ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D,
          δ * (∑ i, vertexRef r i c d + ∑ e ∈ offDiagonal P, cellRef r e c d - refMax r c d) :=
        sum_le_sum fun c _ => sum_le_sum fun d _ => weighted_bound r hP hδ hD c d
    _ = _ := by
        simp only [← mul_sum, sum_sub_distrib, sum_add_distrib]
        congr 1
        have h1 : ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, ∑ i, vertexRef r i c d =
            ∑ i, ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, vertexRef r i c d :=
          (sum_congr rfl fun c _ => sum_comm).trans sum_comm
        have h2 : ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D,
            ∑ e ∈ offDiagonal P, cellRef r e c d =
            ∑ e ∈ offDiagonal P, ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D,
              cellRef r e c d :=
          (sum_congr rfl fun c _ => sum_comm).trans sum_comm
        rw [h1, h2, sum_congr rfl fun i _ => sum_vertexRef r hP hdiag i,
          sum_congr rfl fun e he => sum_cellRef r he]

end B0184
