module

public import B0194.Rank.RowCoordinates
public import B0194.Rank.OreRank
public import B0194.Rank.Twisting

@[expose] public noncomputable section

namespace B0194

open Matrix

variable {R D : Type*} [Ring R] [DivisionRing D]

theorem SylvesterRank.rank_diagonal_const (s : SylvesterRank R) (a : R) (n : ℕ) :
    s.rank (diagonal (fun _ : Fin n => a)) = n * s.scalarRank a := by
  let M := Matrix.of fun (_ _ : Fin 1) => a
  let e := Equiv.uniqueProd (Fin n) (Fin 1)
  have he : blockDiagonal (fun _ : Fin n => M) =
      (diagonal (fun _ : Fin n => a)).submatrix e e := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [blockDiagonal_apply', e, M, diagonal_apply]
  have h := s.rankOf_blockDiagonal M n
  rw [he, s.rankOf_submatrix_equiv, s.rankOf_fin, s.rankOf_fin] at h
  exact h

namespace LeftOre

variable [Nontrivial R] [NoZeroDivisors R] (ho : LeftOre R) (φ : R →+* D)
  (hi : Function.Injective φ) (hg : Subfield.closure (Set.range φ) = ⊤)
  (s : SylvesterRank R) (hs : ∀ a : R, a ≠ 0 → s.scalarRank a = 1) {m n : ℕ}

include ho hi hg in
theorem matrix_denominator (A : Mat D m n) :
    ∃ (a : R) (B : Mat R m n), a ≠ 0 ∧ B.map φ = diagonal (fun _ => φ a) * A := by
  obtain ⟨a, ha, he⟩ := ho.common_denominator hi (fun p : Fin m × Fin n => A p.1 p.2)
    Finset.univ (by simp [hg])
  choose B hB using fun i j => he (i, j) (Finset.mem_univ _)
  refine ⟨a, B, ha, Matrix.ext fun i j => ?_⟩
  rw [diagonal_mul]
  exact hB i j

include ho hi hg hs in
theorem rowRank_le (A : Mat R m n) : (rowRank (A.map φ) : ℝ) ≤ s.rank A := by
  obtain ⟨r, p, B, hr, hb⟩ := exists_column_selection (A.map φ)
  obtain ⟨a, C, ha, hc⟩ := ho.matrix_denominator φ hi hg B
  have he : (C * A).submatrix id p = diagonal (fun _ : Fin r => a) := by
    refine Matrix.ext fun i j => hi ?_
    have h := congrArg (fun M => M i j) hb
    simp only [submatrix_apply, id_eq] at h
    change ((C * A).map φ) i (p j) = φ (diagonal (fun _ : Fin r => a) i j)
    rw [Matrix.map_mul, hc, Matrix.mul_assoc,
      diagonal_mul, h, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  have hl := (s.rank_submatrix_le (C * A) id p).trans (s.rank_mul_le_right C A)
  rwa [he, s.rank_diagonal_const, hs a ha, mul_one, hr] at hl

include ho hi hg hs in
theorem rank_eq_of_scalar (A : Mat R m n) : s.rank A = rowRank (A.map φ) := by
  refine le_antisymm ?_ (ho.rowRank_le φ hi hg s hs A)
  obtain ⟨r, B, hb, hr, ht⟩ := exists_row_relations (A.map φ)
  obtain ⟨a, C, ha, hc⟩ := ho.matrix_denominator φ hi hg B
  have hz : C * A = 0 := by
    have hh : (C * A).map φ = 0 := by
      rw [Matrix.map_mul, hc, Matrix.mul_assoc, hb, Matrix.mul_zero]
    exact Matrix.ext fun i j => hi ((congrArg (fun M => M i j) hh).trans (map_zero φ).symm)
  have hn : φ a ≠ 0 := fun h => ha (hi (h.trans (map_zero _).symm))
  let L := diagonal (fun _ : Fin r => (φ a)⁻¹)
  have he : L * C.map φ = B := by
    rw [hc, ← Matrix.mul_assoc]
    have hl : L * diagonal (fun _ : Fin r => φ a) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [L, Matrix.one_apply, h, hn]
    rw [hl, Matrix.one_mul]
  have hl := (rowRank_mul_le L (C.map φ)).2
  rw [he, hr] at hl
  have hl' : (r : ℝ) ≤ rowRank (C.map φ) := by exact_mod_cast hl
  have ht' : (rowRank (A.map φ) : ℝ) + r = m := by exact_mod_cast ht
  linarith [ho.rowRank_le φ hi hg s hs C, s.rank_add_le_of_mul_zero C A hz]

include ho hi hs in
theorem rank_eq_of_scalar_of_injective (A : Mat R m n) : s.rank A = rowRank (A.map φ) := by
  obtain ⟨L, _, ψ, hj, hc⟩ := ho.exists_generated
  let r := representationRank (Matrix.scalar (Fin 1) : L →+* Matrix (Fin 1) (Fin 1) L)
  rw [ho.rank_eq_of_scalar ψ hj hc s hs A, ← r.rank_eq_rowRank]
  exact ho.rank_eq φ hi ψ (fun x hx =>
    isUnit_iff_ne_zero.mpr (fun h => hx (hj (h.trans (map_zero ψ).symm)))) r A

end LeftOre

end B0194
