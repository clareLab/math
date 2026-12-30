module

public import B0192.Criteria.Incidence.Minimizer

@[expose] public section

namespace B0192

open Matrix
open LinearMap (range ker)

variable {D : Type*} [DivisionRing D] {I : Type*} [DecidableEq I] [Fintype I]
  {ι : I → Type*} [∀ i, Fintype (ι i)] {μ : Type*} [Fintype μ]
  {E : I → Type*} [∀ i, DivisionRing (E i)]

def IsBlockIncidenceRank (f : ∀ i, E i →+* D) (P Q : Matrix μ (Σ i, ι i) D) : Prop :=
  ∃ (l r : I → ℕ) (L : ∀ i, Matrix (ι i) (Fin (l i)) (E i))
      (V : ∀ i, Matrix (ι i) (Fin (r i)) (E i)),
    columnRank (P + Q) = blockIncidenceCost f P Q L ∧
    columnRank (P + Q) = blockIncidenceCost f P Q V ∧
    ∀ (n : I → ℕ) (W : ∀ i, Matrix (ι i) (Fin (n i)) (E i)),
      columnRank (P + Q) ≤ blockIncidenceCost f P Q W ∧
      (columnRank (P + Q) = blockIncidenceCost f P Q W →
        ker (mulVecRight (P + Q)) ≤ range (mulVecRight (incidenceBlock f W)) ∧
        ∀ i, range (mulVecRight (W i)) ≤ range (mulVecRight (V i))) ∧
      (ker (mulVecRight (P + Q)) ≤ range (mulVecRight (incidenceBlock f W)) →
        ∀ i, range (mulVecRight (L i)) ≤ range (mulVecRight (W i)))

theorem exists_greatest_block_minimizer (f : ∀ i, E i →+* D) (P Q : Matrix μ (Σ i, ι i) D)
    {l : I → ℕ} (L : ∀ i, Matrix (ι i) (Fin (l i)) (E i))
    (hl : columnRank (P + Q) = blockIncidenceCost f P Q L) :
    ∃ (r : I → ℕ) (V : ∀ i, Matrix (ι i) (Fin (r i)) (E i)),
      columnRank (P + Q) = blockIncidenceCost f P Q V ∧
      ∀ (n : I → ℕ) (W : ∀ i, Matrix (ι i) (Fin (n i)) (E i)),
        columnRank (P + Q) = blockIncidenceCost f P Q W →
          ∀ i, range (mulVecRight (W i)) ≤ range (mulVecRight (V i)) := by
  let p (S : Submodule Dᵐᵒᵖ ((Σ i, ι i) → D)) :=
    ∃ (n : I → ℕ) (W : ∀ i, Matrix (ι i) (Fin (n i)) (E i)),
      range (mulVecRight (incidenceBlock f W)) = S ∧
      columnRank (P + Q) = blockIncidenceCost f P Q W
  have hp : ∃ (m : ℕ) (B : Matrix (Σ i, ι i) (Fin m) D), p (range (mulVecRight B)) := by
    obtain ⟨m, B, hb⟩ := exists_fin_matrix_range (incidenceBlock f L)
    exact ⟨m, B, l, L, hb.symm, hl⟩
  have hs : ∀ S T, p S → p T → p (S ⊔ T) := by
    rintro _ _ ⟨n, V, rfl, hv⟩ ⟨m, W, rfl, hw⟩
    obtain ⟨k, U, hu⟩ := exists_incidenceBlock_sup f V W
    refine ⟨k, U, hu, (blockIncidenceCost_bound f P Q U).2.mpr ?_⟩
    have hv' := (blockIncidenceCost_bound f P Q V).2.mp hv
    have hw' := (blockIncidenceCost_bound f P Q W).2.mp hw
    rw [hu, Submodule.map_sup, Submodule.map_sup]
    exact ⟨hv'.1.trans le_sup_left, sup_le_sup hv'.2 hw'.2⟩
  obtain ⟨_, _, ⟨r, V, he, hv⟩, h⟩ := exists_greatest_matrix_range p hp hs
  refine ⟨r, V, hv, fun n W hw => (range_incidenceBlock_le_iff f W V).mp ?_⟩
  obtain ⟨m, B, hb⟩ := exists_fin_matrix_range (incidenceBlock f W)
  rw [he, ← hb]
  exact h m B ⟨n, W, hb.symm, hw⟩

variable {G U : Type*} [Group G] [Group U] {deg : U →* G} {φ : U →* Dˣ}
  {H : I → Subgroup G} {P Q : Matrix μ (Σ i, ι i) D}

theorem HasIncidenceRankFormula.minimizers
    (hs : HasIncidenceRankFormula deg φ H (P + Q) Q) :
    IsBlockIncidenceRank (fun i => (unitClosure deg φ (H i)).subtype) P Q := by
  let f := fun i => (unitClosure deg φ (H i)).subtype
  obtain ⟨X, hx, hk⟩ := exists_kernel_matrix (P + Q)
  choose l L Z hw _ hz using fun i =>
    exists_scalar_factorization (f i) (X.submatrix (Sigma.mk i) id)
  have hl : columnRank (P + Q) = blockIncidenceCost f P Q L := by
    apply (blockIncidenceCost_bound f P Q L).2.mpr
    constructor
    · rw [← hk, incidenceBlock, range_blockDiagonal'_iff]
      exact fun i => (range_mulVecRight_le_iff _ _).mpr ⟨Z i, hw i⟩
    rw [← LinearMap.range_comp, ← LinearMap.range_comp,
      ← mulVecRight_mul, ← mulVecRight_mul]
    apply (range_mulVecRight_le_iff _ _).mpr
    apply exists_mul_of_left_annihilator
    exact hs X l L Z hx hk hw hz
  obtain ⟨r, V, hv, hmax⟩ := exists_greatest_block_minimizer f P Q L hl
  refine ⟨l, r, L, V, hl, hv, fun n W => ?_⟩
  obtain ⟨hb, he⟩ := blockIncidenceCost_bound f P Q W
  refine ⟨hb, fun h => ⟨(he.mp h).1, hmax n W h⟩, fun h i => ?_⟩
  rw [← hk, incidenceBlock, range_blockDiagonal'_iff] at h
  have hi := h i
  rw [hw i] at hi
  exact (hz i).le_of_factorization (L i) (W i) hi

end B0192
