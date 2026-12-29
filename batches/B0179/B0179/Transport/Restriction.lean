module

public import B0177.Realization.Criterion
public import B0179.Statements.Main

@[expose] public noncomputable section

namespace B0179

open B0177

open PPFormula Matrix

universe u

namespace PPFormula

open B0177.PPFormula

variable {R : Type u} [Ring R] {n : ℕ} (r : SylvesterRank R) (V : PPFormula R (Fin n))

def imageDim (A : RM R n n) := (PPFormula.map A V).dim r

theorem imageDim_add (A B : RM R n n) :
    imageDim r V (A + B) ≤ imageDim r V A + imageDim r V B := by
  refine le_trans (dim_le_of_implies r ?_) (dim_sup_le r (PPFormula.map A V) (PPFormula.map B V))
  intro M _ _ z hz
  rw [mem_map_sol] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [mem_sup_sol]
  exact ⟨_, (mem_map_sol _ _ _).mpr ⟨x, hx, rfl⟩, _, (mem_map_sol _ _ _).mpr ⟨x, hx, rfl⟩,
    (add_smulVec _ _ _).symm⟩

theorem imageDim_mul (A B : RM R n n) :
    imageDim r V (A * B) ≤ imageDim r V B := by
  refine le_trans (dim_le_of_implies r ?_) (dim_map_le r A (PPFormula.map B V))
  intro M _ _ z hz
  rw [mem_map_sol] at hz ⊢
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨_, (mem_map_sol _ _ _).mpr ⟨x, hx, rfl⟩, (mul_smulVec _ _ x).symm⟩

theorem imageDim_le_rank (A : RM R n n) : imageDim r V A ≤ r.rank A := by
  rw [← r.rankOn_fin, ← dim_map_top]
  refine dim_le_of_implies r fun M _ _ z hz => ?_
  rw [mem_map_sol] at hz ⊢
  obtain ⟨x, _, rfl⟩ := hz
  exact ⟨x, mem_top_sol _, rfl⟩

theorem imageDim_zero : imageDim r V 0 = 0 := by
  have h := imageDim_le_rank r V 0
  rw [r.rank_zero] at h
  exact le_antisymm h (dim_nonneg _ _)

theorem imageDim_one : imageDim r V 1 = V.dim r := by
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext z
  simp [mem_map_sol, one_smulVec]

theorem imageDim_le_of_eq {A B : RM R n n}
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M] (x : Fin n → M),
      x ∈ V.sol M → smulVec A x = smulVec B x) : imageDim r V A ≤ r.rank B := by
  refine le_trans (dim_le_of_implies r ?_) (imageDim_le_rank r V B)
  intro M _ _ z hz
  rw [mem_map_sol] at hz ⊢
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨x, hx, (h M x hx).symm⟩

theorem imageDim_sum {ι : Type} (s : Finset ι) (A : ι → RM R n n) :
    imageDim r V (∑ i ∈ s, A i) ≤ ∑ i ∈ s, imageDim r V (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, imageDim_zero, le_refl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (imageDim_add _ _ _ _).trans (add_le_add le_rfl ih)

theorem dim_le_of_inverse {b : ℕ} (J L : Fin b → RM R n n) :
    V.dim r ≤ r.rank (1 - ∑ i, L i * J i) + ∑ i, imageDim r V (J i) := by
  rw [← imageDim_one]
  have h := imageDim_add r V (1 - ∑ i, L i * J i) (∑ i, L i * J i)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add (imageDim_le_rank _ _ _)
    ((imageDim_sum r V _ (fun i => L i * J i)).trans
      (Finset.sum_le_sum fun i _ => imageDim_mul _ _ _ _)))

theorem imageDim_le_of_constraints (J : RM R n n) (A B C : RM R n n) :
    imageDim r V J ≤ (((ker A).inf (ker B)).inf (ker C)).dim r +
      imageDim r V (A * J) + imageDim r V (B * J) + imageDim r V (C * J) := by
  let W := PPFormula.map J V
  have h (P : RM R n n) : W.dim r = (W.inf (ker P)).dim r + imageDim r V (P * J) := by
    have he := dim_eq_kernel_add_map r P W
    rw [he]
    congr 1
    · refine dim_eq_of_sol_eq r fun M _ _ => ?_
      ext z
      rw [mem_kernel_sol, mem_inf_sol, mem_ker_sol]
    · refine dim_eq_of_sol_eq r fun M _ _ => ?_
      ext z
      rw [mem_map_sol, mem_map_sol]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [show W = PPFormula.map J V from rfl, mem_map_sol] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, hy, mul_smulVec _ _ _⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, (mem_map_sol _ _ _).mpr ⟨x, hx, rfl⟩, (mul_smulVec _ _ x).symm⟩
  have hi (P Q : PPFormula R (Fin n)) :
      (W.inf P).dim r + (W.inf Q).dim r ≤ W.dim r + (W.inf (P.inf Q)).dim r := by
    rw [← dim_sup_add_dim_inf]
    apply add_le_add
    · refine dim_le_of_implies r fun M _ _ z hz => ?_
      rw [mem_sup_sol] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      exact W.add_mem_sol ((mem_inf_sol _ _ _).mp hx).1 ((mem_inf_sol _ _ _).mp hy).1
    · refine dim_le_of_implies r fun M _ _ z hz => ?_
      simp only [mem_inf_sol] at hz ⊢
      exact ⟨hz.1.1, hz.1.2, hz.2.2⟩
  change W.dim r ≤ _
  linarith [hi (ker A) (ker B), hi ((ker A).inf (ker B)) (ker C), h A, h B, h C,
    dim_le_of_implies r (inf_implies_right W (((ker A).inf (ker B)).inf (ker C)))]

end PPFormula

end B0179
