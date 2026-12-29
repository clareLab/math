module

public import B0184.Bound.Incident

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P) [Nonempty A]

theorem sum_overlap_le (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) (D : ℕ)
    (hD : ∀ i, offDiagonalDegree P i ≤ D) :
    ∑ e ∈ offDiagonal P, edgeOverlap r e ≤ D * (∑ i, incidentMass P i +
      ∑ e ∈ offDiagonal P, P e -
        ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, refMax r c d) := by
  unfold edgeOverlap
  rw [show ∑ e ∈ offDiagonal P, ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D,
      min (vertexRef r e.1 c d) (vertexRef r e.2 c d) =
      ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, ∑ e ∈ offDiagonal P,
      min (vertexRef r e.1 c d) (vertexRef r e.2 c d) from
    sum_comm.trans (sum_congr rfl fun c _ => sum_comm)]
  calc ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, ∑ e ∈ offDiagonal P,
        min (vertexRef r e.1 c d) (vertexRef r e.2 c d)
      ≤ ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D,
          D * (∑ i, vertexRef r i c d + ∑ e ∈ offDiagonal P, cellRef r e c d - refMax r c d) :=
        sum_le_sum fun c _ => sum_le_sum fun d _ => overlap_bound r hP D hD c d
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

theorem overlap_log_bound (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) (D : ℕ) (hD1 : 1 ≤ D)
    (hD : ∀ i, offDiagonalDegree P i ≤ D) :
    ∑ e ∈ offDiagonal P, P e * log (edgeOverlap r e / P e) ≤
      (∑ e ∈ offDiagonal P, P e) * log D +
        (∑ i, incidentMass P i + ∑ e ∈ offDiagonal P, P e -
          ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, refMax r c d) -
        ∑ e ∈ offDiagonal P, P e := by
  set α := ∑ e ∈ offDiagonal P, P e with hα
  set Λ := ∑ i, incidentMass P i + α -
    ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, refMax r c d with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have := sum_refMax_le r hP hdiag
    linarith
  rcases (offDiagonal P).eq_empty_or_nonempty with hE | hE
  · simp only [hα, hE, sum_empty, zero_mul, zero_add, sub_zero]
    exact hΛ0
  obtain ⟨e₀, he₀⟩ := hE
  have hw : ∀ e ∈ offDiagonal P, 0 < P e := fun e he => (mem_offDiagonal.1 he).2
  have hαpos : 0 < α := lt_of_lt_of_le (hw e₀ he₀)
    (single_le_sum (fun e _ => hP.1 e) he₀)
  have hlampos : ∀ e ∈ offDiagonal P, 0 < edgeOverlap r e := fun e he =>
    edgeOverlap_pos r hP hdiag he
  have hslam : 0 < ∑ e ∈ offDiagonal P, edgeOverlap r e :=
    sum_pos (fun e he => hlampos e he) ⟨e₀, he₀⟩
  have hOverlap := sum_overlap_le r hP hdiag D hD
  rw [← hα, ← hΛ] at hOverlap
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hΛpos : 0 < Λ := by
    by_contra h
    have : Λ ≤ 0 := le_of_not_gt h
    have : (D : ℝ) * Λ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hDpos.le this
    linarith
  set w : A × A → ℝ := fun z => if z ∈ offDiagonal P then P z else 0 with hwdef
  set F : A × A → ℝ := fun z => edgeOverlap r z / P z with hFdef
  have hj := sum_mul_log_le w F (fun z => by simp only [hwdef]; split_ifs <;> simp [hP.1 z])
    (fun z hz => by
      simp only [hwdef] at hz
      split_ifs at hz with h
      · exact div_pos (hlampos z h) (hw z h)
      · exact absurd hz (lt_irrefl 0))
  have e1 : ∑ z, w z * log (F z) = ∑ e ∈ offDiagonal P, P e * log (edgeOverlap r e / P e) := by
    simp only [hwdef, hFdef, ite_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext z
    simp
  have e2 : ∑ z, w z = α := by
    simp only [hwdef]
    rw [← sum_filter, hα]
    congr 1
    ext z
    simp
  have e3 : ∑ z, w z * F z = ∑ e ∈ offDiagonal P, edgeOverlap r e := by
    simp only [hwdef, hFdef, ite_mul, zero_mul]
    rw [← sum_filter]
    rw [show (univ.filter fun z => z ∈ offDiagonal P) = offDiagonal P by ext z; simp]
    refine sum_congr rfl fun e he => ?_
    field_simp [(hw e he).ne']
  rw [e1, e2, e3] at hj
  have h4 : log ((∑ e ∈ offDiagonal P, edgeOverlap r e) / α) ≤ log (D * Λ / α) :=
    Real.log_le_log (div_pos hslam hαpos) (div_le_div_of_nonneg_right hOverlap hαpos.le)
  have h5 : log (D * Λ / α) = log D + log (Λ / α) := by
    rw [mul_div_assoc, Real.log_mul hDpos.ne' (div_pos hΛpos hαpos).ne']
  have h6 : log (Λ / α) ≤ Λ / α - 1 := Real.log_le_sub_one_of_pos (div_pos hΛpos hαpos)
  have h7 : α * (Λ / α - 1) = Λ - α := by field_simp
  have := mul_le_mul_of_nonneg_left h4 hαpos.le
  have := mul_le_mul_of_nonneg_left h6 hαpos.le
  rw [h5] at *
  nlinarith

end B0184
