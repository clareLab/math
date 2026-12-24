module

public import B0033.Core.Main
public import B0033.Reduction.Complex
public import B0033.Statements.Main

@[expose] public section

namespace B0033

universe u v w

theorem near_additive_integers : Statements.NearAdditiveIntegers.{u, v, w} := by
  intro k _ _ L _ _ M _ _ r f hf j
  let h : ℤ → L →ₗ[k] M := fun a => f a - a • f 1
  have h1 : h 1 = 0 := by simp [h]
  have hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r := fun a b => by
    show ((f (a + b) - (a + b) • f 1) - (f a - a • f 1) - (f b - b • f 1)).rank ≤ r
    rw [defect_sub_smul_eq]
    exact hf a b
  obtain ⟨N, hNodd, hj⟩ := exists_odd_rank_le h1 hd j
  have hfin : (h N).rank < Cardinal.aleph0 :=
    (rank_natCast_le h1 hd N).trans_lt Cardinal.natCast_lt_aleph0
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  obtain ⟨g, g1, gN, gd⟩ := exists_matrix_model h h1 hd N hn
  obtain ⟨g', g1', gN', gd'⟩ := exists_complex_model g g1 gN gd
  have hcore := dim_le_of_isUnit hNodd g' g1' gN' gd'
  calc (f j - j • f 1).rank = (h j).rank := rfl
    _ ≤ (h N).rank + ((3 * r : ℕ) : Cardinal) := hj
    _ = ((n + 3 * r : ℕ) : Cardinal) := by rw [hn, Nat.cast_add]
    _ ≤ ((20000 * r : ℕ) : Cardinal) := by exact_mod_cast (by omega : n + 3 * r ≤ 20000 * r)

end B0033
