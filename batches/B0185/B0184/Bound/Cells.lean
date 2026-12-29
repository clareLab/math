module

public import B0184.Bound.Variational

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω α γ : Type} [Fintype Ω]

theorem sum_law_pair_snd {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → α) (h : Ω → γ) (c : γ) :
    ∑ a ∈ supportImage μ f, law μ (fun ω => (h ω, f ω)) (c, a) = law μ h c := by
  rw [← sum_law_pair hμ f h c]
  refine sum_congr rfl fun a _ => ?_
  rw [law_eq_sum_pos hμ, law_eq_sum_pos hμ]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  tauto

variable {A : Type} [Fintype A] {P : Table A A}

theorem incidentMass_eq (P : Table A A) (i : A) :
    incidentMass P i = P (i, i) + ∑ z ∈ incidentCells P i, P z := rfl

theorem offDiagonalDegree_eq (P : Table A A) (i : A) :
    offDiagonalDegree P i = (incidentCells P i).card := rfl

theorem mem_offDiagonal {z : A × A} : z ∈ offDiagonal P ↔ z.1 ≠ z.2 ∧ 0 < P z := by
  simp [offDiagonal]

def recMass (r : Extension P) (R : r.Ω → ℕ) (z : A × A) (c : ℕ) : ℝ :=
  law r.μ (fun ω => ((r.X ω, r.Y ω), R ω)) (z, c)

def recIncident (r : Extension P) (R : r.Ω → ℕ) (i : A) (c : ℕ) : ℝ :=
  recMass r R (i, i) c + ∑ z ∈ incidentCells P i, recMass r R z c

section Masses

variable (r : Extension P) (R : r.Ω → ℕ)

omit [Fintype A] in
theorem recMass_nonneg (z : A × A) (c : ℕ) : 0 ≤ recMass r R z c := law_nonneg r.isLaw.1 _ _

omit [Fintype A] in
theorem recMass_le (z : A × A) (c : ℕ) : recMass r R z c ≤ P z := by
  rw [← congrFun r.marginal z]
  exact law_le_law r.isLaw.1 fun ω h => (Prod.mk.inj h).1

omit [Fintype A] in
theorem sum_recMass (z : A × A) : ∑ c ∈ supportImage r.μ R, recMass r R z c = P z := by
  rw [← congrFun r.marginal z]
  exact sum_law_pair_snd r.isLaw.1 R (fun ω => (r.X ω, r.Y ω)) z

theorem recIncident_nonneg (i : A) (c : ℕ) : 0 ≤ recIncident r R i c :=
  add_nonneg (recMass_nonneg r R _ _) (sum_nonneg fun _ _ => recMass_nonneg r R _ _)

theorem sum_recIncident (i : A) :
    ∑ c ∈ supportImage r.μ R, recIncident r R i c = incidentMass P i := by
  simp only [recIncident, sum_add_distrib]
  rw [sum_comm, sum_recMass, incidentMass_eq]
  congr 1
  exact sum_congr rfl fun z _ => sum_recMass r R z

omit [Fintype A] in
theorem recMass_eq_zero {z : A × A} (h : P z = 0) (c : ℕ) : recMass r R z c = 0 :=
  le_antisymm (h ▸ recMass_le r R z c) (recMass_nonneg r R z c)

theorem recMass_le_incident_left {z : A × A} (hz : z ∈ offDiagonal P) (c : ℕ) :
    recMass r R z c ≤ recIncident r R z.1 c := by
  unfold recIncident
  have hm : z ∈ incidentCells P z.1 := by simp [incidentCells, hz]
  have := single_le_sum (f := fun z => recMass r R z c) (fun z _ => recMass_nonneg r R z c) hm
  linarith [recMass_nonneg r R (z.1, z.1) c]

theorem recMass_le_incident_right {z : A × A} (hz : z ∈ offDiagonal P) (c : ℕ) :
    recMass r R z c ≤ recIncident r R z.2 c := by
  unfold recIncident
  have hm : z ∈ incidentCells P z.2 := by simp [incidentCells, hz]
  have := single_le_sum (f := fun z => recMass r R z c) (fun z _ => recMass_nonneg r R z c) hm
  linarith [recMass_nonneg r R (z.2, z.2) c]

theorem rowMass (i : A) (c : ℕ) :
    law r.μ (fun ω => (r.X ω, R ω)) (i, c) = ∑ j, recMass r R (i, j) c := by
  rw [law_eq_sum_pair r.μ (fun ω => (r.X ω, R ω)) r.Y (i, c)]
  refine sum_congr rfl fun j _ => ?_
  unfold recMass
  rw [law_def, law_def]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  tauto

theorem colMass (j : A) (c : ℕ) :
    law r.μ (fun ω => (r.Y ω, R ω)) (j, c) = ∑ i, recMass r R (i, j) c := by
  rw [law_eq_sum_pair r.μ (fun ω => (r.Y ω, R ω)) r.X (j, c)]
  refine sum_congr rfl fun i _ => ?_
  unfold recMass
  rw [law_def, law_def]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  tauto

end Masses

theorem filter_row_eq (P : Table A A) (i : A) :
    (offDiagonal P).filter (fun z => z.1 = i) =
      ((univ : Finset A).filter fun j => j ≠ i ∧ 0 < P (i, j)).image (fun j => (i, j)) := by
  ext ⟨k, j⟩
  simp only [mem_filter, mem_offDiagonal, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hne, hp⟩, rfl⟩
    exact ⟨j, ⟨Ne.symm hne, hp⟩, rfl, rfl⟩
  · rintro ⟨j', ⟨hne, hp⟩, rfl, rfl⟩
    exact ⟨⟨Ne.symm hne, hp⟩, rfl⟩

theorem filter_col_eq (P : Table A A) (j : A) :
    (offDiagonal P).filter (fun z => z.2 = j) =
      ((univ : Finset A).filter fun i => i ≠ j ∧ 0 < P (i, j)).image (fun i => (i, j)) := by
  ext ⟨i, k⟩
  simp only [mem_filter, mem_offDiagonal, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hne, hp⟩, rfl⟩
    exact ⟨i, ⟨hne, hp⟩, rfl, rfl⟩
  · rintro ⟨i', ⟨hne, hp⟩, rfl, rfl⟩
    exact ⟨⟨hne, hp⟩, rfl⟩

theorem sum_row_split (hP : ∀ z, 0 ≤ P z) (i : A) (g : A × A → ℝ)
    (hg : ∀ z, P z = 0 → g z = 0) :
    ∑ j, g (i, j) = g (i, i) + ∑ z ∈ (offDiagonal P).filter (fun z => z.1 = i), g z := by
  rw [← add_sum_erase _ _ (mem_univ i), filter_row_eq, sum_image (fun _ _ _ _ h =>
    (Prod.mk.inj h).2)]
  congr 1
  rw [← sum_filter_add_sum_filter_not ((univ : Finset A).erase i) (fun j => 0 < P (i, j))]
  have h0 : ∑ j ∈ ((univ : Finset A).erase i).filter (fun j => ¬ 0 < P (i, j)), g (i, j) = 0 :=
    sum_eq_zero fun j hj => by
      simp only [mem_filter] at hj
      exact hg _ (le_antisymm (not_lt.1 hj.2) (hP _))
  rw [h0, add_zero]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp [and_comm]

theorem sum_col_split (hP : ∀ z, 0 ≤ P z) (j : A) (g : A × A → ℝ)
    (hg : ∀ z, P z = 0 → g z = 0) :
    ∑ i, g (i, j) = g (j, j) + ∑ z ∈ (offDiagonal P).filter (fun z => z.2 = j), g z := by
  rw [← add_sum_erase _ _ (mem_univ j), filter_col_eq, sum_image (fun _ _ _ _ h =>
    (Prod.mk.inj h).1)]
  congr 1
  rw [← sum_filter_add_sum_filter_not ((univ : Finset A).erase j) (fun i => 0 < P (i, j))]
  have h0 : ∑ i ∈ ((univ : Finset A).erase j).filter (fun i => ¬ 0 < P (i, j)), g (i, j) = 0 :=
    sum_eq_zero fun i hi => by
      simp only [mem_filter] at hi
      exact hg _ (le_antisymm (not_lt.1 hi.2) (hP _))
  rw [h0, add_zero]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp [and_comm]

theorem incidentCells_split (P : Table A A) (i : A) (g : A × A → ℝ) :
    ∑ z ∈ incidentCells P i, g z = ∑ z ∈ (offDiagonal P).filter (fun z => z.1 = i), g z +
      ∑ z ∈ (offDiagonal P).filter (fun z => z.2 = i), g z := by
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext z
    simp [incidentCells, filter_or]
  · rw [disjoint_filter]
    intro z hz h1 h2
    exact (mem_offDiagonal.1 hz).1 (h1.trans h2.symm)

theorem sum_diag_offDiagonal (hP : ∀ z, 0 ≤ P z) (g : A × A → ℝ)
    (hg : ∀ z, P z = 0 → g z = 0) :
    ∑ z, g z = ∑ i, g (i, i) + ∑ z ∈ offDiagonal P, g z := by
  rw [Fintype.sum_prod_type]
  rw [show ∑ z ∈ offDiagonal P, g z = ∑ i, ∑ z ∈ (offDiagonal P).filter (fun z => z.1 = i), g z
    from (sum_fiberwise_of_maps_to (fun z _ => mem_univ z.1) g).symm]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_row_split hP i (fun z => g z) hg

theorem sum_incidentMass (hP : IsLaw P) :
    ∑ i, incidentMass P i = 1 + ∑ z ∈ offDiagonal P, P z := by
  have h1 : ∑ i, ∑ z ∈ incidentCells P i, P z = 2 * ∑ z ∈ offDiagonal P, P z := by
    simp only [incidentCells_split, sum_add_distrib]
    rw [(sum_fiberwise_of_maps_to (fun z _ => mem_univ z.1) P),
      (sum_fiberwise_of_maps_to (fun z _ => mem_univ z.2) P)]
    ring
  have h2 := sum_diag_offDiagonal hP.1 P fun _ h => h
  rw [hP.2] at h2
  simp only [incidentMass_eq, sum_add_distrib, h1]
  linarith

end B0184
