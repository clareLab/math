module

public import B0184.Bound.Edge

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P)

theorem sum_vertexRef (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) (i : A) :
    ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, vertexRef r i c d =
      incidentMass P i := by
  have hb : 0 < incidentMass P i :=
    lt_of_lt_of_le (hdiag _) (le_add_of_nonneg_right (sum_nonneg fun _ _ => hP.1 _))
  unfold vertexRef
  simp_rw [← sum_div, ← mul_sum, ← sum_mul, sum_recIncident]
  field_simp

theorem sum_cellRef {e : A × A} (he : e ∈ offDiagonal P) :
    ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, cellRef r e c d = P e := by
  have hw := (mem_offDiagonal.1 he).2
  unfold cellRef
  simp_rw [← sum_div, ← mul_sum, ← sum_mul, sum_recMass]
  field_simp

section Main

variable [Nonempty A]

theorem sum_refMax_le (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) :
    ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, refMax r c d ≤
      ∑ i, incidentMass P i + ∑ e ∈ offDiagonal P, P e := by
  have hpt : ∀ c d, refMax r c d ≤
      ∑ i, vertexRef r i c d + ∑ e ∈ offDiagonal P, cellRef r e c d := by
    intro c d
    obtain ⟨i₀, -, hi₀⟩ := exists_max_image univ (fun i => vertexRef r i c d) univ_nonempty
    have := refMax_le_sum r hP c d i₀ fun i => hi₀ i (mem_univ i)
    have : vertexRef r i₀ c d ≤ ∑ i, vertexRef r i c d :=
      single_le_sum (fun i _ => vertexRef_nonneg r hP i c d) (mem_univ i₀)
    linarith
  calc ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D, refMax r c d
      ≤ ∑ c ∈ supportImage r.μ r.C, ∑ d ∈ supportImage r.μ r.D,
          (∑ i, vertexRef r i c d + ∑ e ∈ offDiagonal P, cellRef r e c d) :=
        sum_le_sum fun c _ => sum_le_sum fun d _ => hpt c d
    _ = ∑ i, incidentMass P i + ∑ e ∈ offDiagonal P, P e := by
        simp only [sum_add_distrib]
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

omit [Nonempty A] in
theorem edgeOverlap_pos (hP : IsLaw P) (hdiag : ∀ i, 0 < P (i, i)) {e : A × A}
    (he : e ∈ offDiagonal P) : 0 < edgeOverlap r e := by
  have hw := (mem_offDiagonal.1 he).2
  obtain ⟨ω, hω, hZ⟩ : ∃ ω, 0 < r.μ ω ∧ (r.X ω, r.Y ω) = e := by
    have := law_cell_sum r e
    by_contra h
    push Not at h
    have : ∑ ω, (if (r.X ω, r.Y ω) = e then r.μ ω else 0) ≤ 0 :=
      sum_nonpos fun ω _ => by
        split_ifs with h1
        · exact le_of_not_gt fun h2 => absurd (h ω h2) (not_not.2 h1)
        · exact le_refl 0
    linarith
  have hc : 0 < recMass r r.C e (r.C ω) := by
    rw [← hZ]; exact law_pos r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), r.C ω)) hω
  have hd : 0 < recMass r r.D e (r.D ω) := by
    rw [← hZ]; exact law_pos r.isLaw.1 (fun ω => ((r.X ω, r.Y ω), r.D ω)) hω
  have hv : ∀ i ∈ ({e.1, e.2} : Finset A), 0 < vertexRef r i (r.C ω) (r.D ω) := by
    intro i hi
    have hb : 0 < incidentMass P i :=
      lt_of_lt_of_le (hdiag _) (le_add_of_nonneg_right (sum_nonneg fun _ _ => hP.1 _))
    simp only [mem_insert, mem_singleton] at hi
    unfold vertexRef
    rcases hi with rfl | rfl
    · have := hc.trans_le (recMass_le_incident_left r r.C he _)
      have := hd.trans_le (recMass_le_incident_left r r.D he _)
      positivity
    · have := hc.trans_le (recMass_le_incident_right r r.C he _)
      have := hd.trans_le (recMass_le_incident_right r r.D he _)
      positivity
  have hnn : ∀ c d, 0 ≤ min (vertexRef r e.1 c d) (vertexRef r e.2 c d) := fun c d =>
    le_min (vertexRef_nonneg r hP _ c d) (vertexRef_nonneg r hP _ c d)
  refine sum_pos' (fun c _ => sum_nonneg fun d _ => hnn c d)
    ⟨r.C ω, mem_supportImage.2 ⟨ω, hω, rfl⟩, ?_⟩
  exact sum_pos' (fun d _ => hnn _ d) ⟨r.D ω, mem_supportImage.2 ⟨ω, hω, rfl⟩,
    lt_min (hv e.1 (by simp)) (hv e.2 (by simp))⟩

end Main

end B0184
