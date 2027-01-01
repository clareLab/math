module

public import B0194.Rank.RowRestriction

@[expose] public noncomputable section

namespace B0194

open Module Submodule
open scoped Classical

variable {ι κ D Q : Type*} [DivisionRing D] [Group Q]
  (M : Matrix (ι × Q) (κ × Q) D)

def shiftCoordinates (g : Q) : (κ × Q → D) ≃ₗ[D] (κ × Q → D) where
  toFun v p := v (p.1, p.2 * g⁻¹)
  invFun v p := v (p.1, p.2 * g)
  left_inv v := by ext; simp
  right_inv v := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (he : ∀ i j x y g, M (i, x * g) (j, y * g) = M (i, x) (j, y))

include he in
theorem rowsOn_shift (S : Finset Q) (g : Q) :
    rowsOn M (rightShift S g) =
      (rowsOn M S).map (shiftCoordinates g).toLinearMap := by
  have ht (i : ι) (x : Q) : (shiftCoordinates g).toLinearMap (M (i, x)) =
      M (i, x * g) := by
    funext ⟨j, y⟩
    change M (i, x) (j, y * g⁻¹) = _
    simpa using (he i j x (y * g⁻¹) g).symm
  unfold rowsOn
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    refine ⟨_, ⟨i, x * g⁻¹, mem_rightShift.mp hx, rfl⟩, ?_⟩
    simp [ht]
  · rintro ⟨_, ⟨i, x, hx, rfl⟩, rfl⟩
    exact ⟨i, x * g, mem_rightShift.mpr (by simpa), (ht i x).symm⟩

omit [Group Q] in
theorem rowsOn_le_supported (S U : Finset Q)
    (hz : ∀ i j x y, x ∈ S → y ∉ U → M (i, x) (j, y) = 0) :
    rowsOn M S ≤ rowsSupported M U := by
  apply span_le.mpr
  rintro v ⟨i, x, hx, rfl⟩
  exact ⟨subset_span ⟨(i, x), rfl⟩, fun j y => hz i j x y hx⟩

include he in
theorem finrank_rowsOn_shift (S : Finset Q) (g : Q) :
    finrank D (rowsOn M (rightShift S g)) = finrank D (rowsOn M S) := by
  rw [rowsOn_shift M he, LinearEquiv.finrank_map_eq]

variable [Fintype κ] [Fintype Q]
include he in

theorem finite_window_bounds (S U : Finset Q)
    (hz : ∀ i j x y, x ∈ S → y ∉ U → M (i, x) (j, y) = 0) :
    S.card * rowRank M ≤ Fintype.card Q * finrank D (rowsOn M S) ∧
    Fintype.card Q * finrank D (rowsOn M S) ≤ U.card * rowRank M := by
  constructor
  · have h := submodular_translate (fun T => (finrank D (rowsOn M T) : ℤ))
      (by simp [rowsOn_empty]) (submodular_rowsOn M) S (finrank D (rowsOn M S))
      (fun g => by rw [finrank_rowsOn_shift M he])
    rw [rowsOn_univ] at h
    unfold rowRank
    exact_mod_cast h
  · have hl (g : Q) : finrank D (rowsOn M S) ≤
        finrank D (rowsSupported M (rightShift U g)) := by
      rw [← finrank_rowsOn_shift M he S g]
      apply Submodule.finrank_mono
      apply rowsOn_le_supported
      intro i j x y hx hy
      rw [← he i j x y g⁻¹]
      exact hz i j _ _ (mem_rightShift.mp hx) (mt mem_rightShift.mpr hy)
    have h := submodular_translate (fun T => -(finrank D (rowsSupported M T) : ℤ))
      (by simp [rowsSupported_empty]) (supermodular_rowsSupported M) U
      (-(finrank D (rowsOn M S) : ℤ)) (fun g => neg_le_neg (by exact_mod_cast hl g))
    rw [rowsSupported_univ, mul_neg, mul_neg, neg_le_neg_iff] at h
    unfold rowRank
    exact_mod_cast h

end B0194
