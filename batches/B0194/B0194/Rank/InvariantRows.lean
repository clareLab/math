module

public import B0194.Rank.RelationBasis

@[expose] public noncomputable section

namespace B0194

open Matrix
open scoped Classical

variable {D ι κ μ : Type*} [DivisionRing D] [Fintype ι] [Fintype κ]
  (A : Matrix ι κ D) (B : Matrix ι μ D)

omit [Fintype κ] in
theorem rowRelations_mul_right (A' : Matrix ι κ D) (B' : Matrix ι μ D)
    (c : D) (ha : ∀ i j, A i j * c = c * A' i j) (hb : ∀ i j, B i j * c = c * B' i j)
    {v : κ → D} (hv : v ∈ rowRelations A B) : (fun i => v i * c) ∈ rowRelations A' B' := by
  obtain ⟨x, hx, rfl⟩ := (mem_rowRelations A B).mp hv
  refine (mem_rowRelations A' B').mpr ⟨fun i => x i * c, ?_, ?_⟩
  · funext i
    have hh := congrArg (· * c) (congrFun hx i)
    simpa [vecMul, dotProduct, Finset.sum_mul, mul_assoc, hb] using hh
  · funext i
    simp [vecMul, dotProduct, Finset.sum_mul, mul_assoc, ha]

theorem exists_rows_over_centralizer (K : Subfield D)
    (ha : ∀ i j, A i j ∈ K) (hb : ∀ i j, B i j ∈ K)
    (c : D) (h : ∀ v ∈ rowRelations A B, (fun i => v i * c) ∈ rowRelations A B) :
    ∃ (T : Finset κ) (C : Matrix T κ D),
      (∀ i j, C i j ∈ K ∧ Commute (C i j) c) ∧
      LinearMap.range C.vecMulLinear = rowRelations A B := by
  obtain ⟨T, C, hm, hd, hu, he⟩ := exists_normalized_rows (rowRelations A B)
  obtain ⟨f, hf, hk, hl⟩ := exists_right_projection K
  refine ⟨T, C, ?_, he⟩
  intro i j
  have hx := rowRelations_map A B f (fun a b x => hl x _ (ha a b))
    (fun a b x => hl x _ (hb a b)) (hm i)
  have hy : f ∘ C i = C i := hu _ hx _ (hm i) fun k => by
    by_cases h : i = k <;> simp [hd, hf, h]
  have hz : (fun j => C i j * c) = c • C i :=
    hu _ (h _ (hm i)) _ ((rowRelations A B).smul_mem c (hm i)) fun k => by
      by_cases h : i = k <;> simp [hd, h]
  have hj : f (C i j) = C i j := congrFun hy j
  exact ⟨hj ▸ hk (C i j), congrFun hz j⟩

end B0194
