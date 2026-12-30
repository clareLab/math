module

public import B0194.Rank.FiniteWindow

@[expose] public noncomputable section

namespace B0194

open Module Submodule
open scoped Classical

variable {ι κ E Q C : Type*} [DivisionRing E] [Group C]

def assembleRows (V : Submodule E (κ × Q → E)) (b : Q → C) :
    (C → V) →ₗ[E] (κ × (Q × C) → E) where
  toFun v p := (v ((b p.2.1)⁻¹ * p.2.2)).val (p.1, p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem assembleRows_injective (V : Submodule E (κ × Q → E)) (b : Q → C) :
    Function.Injective (assembleRows V b) := by
  intro v w h
  funext c
  apply Subtype.ext
  funext ⟨j, x⟩
  have he := congrFun h (j, x, b x * c)
  simpa [assembleRows] using he

def singleRow (b : Q → C) (c : C) : (κ × Q → E) →ₗ[E] (κ × (Q × C) → E) where
  toFun v p := if (b p.2.1)⁻¹ * p.2.2 = c then v (p.1, p.2.1) else 0
  map_add' v w := by funext p; simp only [Pi.add_apply]; split <;> simp
  map_smul' a v := by funext p; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

variable [Fintype C]
  (M : Matrix (ι × Q) (κ × Q) E) (N : Matrix (ι × (Q × C)) (κ × (Q × C)) E)
  (S : Finset Q) (b : Q → C)
  (he : ∀ i x, x ∈ S → ∀ c, N (i, x, c) = singleRow b ((b x)⁻¹ * c) (M (i, x)))

include he in
theorem rowsOn_product :
    rowsOn N (S ×ˢ Finset.univ) = LinearMap.range (assembleRows (rowsOn M S) b) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, ⟨x, d⟩, hx, rfl⟩
    have hm := (Finset.mem_product.mp hx).1
    rw [he i x hm]
    let v : rowsOn M S := ⟨M (i, x), subset_span ⟨i, x, hm, rfl⟩⟩
    refine ⟨Pi.single ((b x)⁻¹ * d) v, ?_⟩
    funext p
    by_cases h : (b p.2.1)⁻¹ * p.2.2 = (b x)⁻¹ * d <;>
      simp [assembleRows, singleRow, v, h]
  · have hs (c : C) :
        rowsOn M S ≤ (rowsOn N (S ×ˢ Finset.univ)).comap (singleRow b c) := by
      apply span_le.mpr
      rintro _ ⟨i, x, hx, rfl⟩
      apply Submodule.mem_comap.mpr
      exact subset_span ⟨i, (x, b x * c), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩,
        by rw [he i x hx, inv_mul_cancel_left]⟩
    rintro _ ⟨v, rfl⟩
    have ha : assembleRows (rowsOn M S) b v = ∑ c, singleRow b c (v c).val := by
      funext p
      simp [Finset.sum_apply, singleRow, assembleRows]
    rw [ha]
    exact Submodule.sum_mem _ fun c _ => hs c (v c).property

include he in
theorem finrank_rowsOn_product [Fintype κ] [Fintype Q] :
    finrank E (rowsOn N (S ×ˢ Finset.univ)) = Fintype.card C * finrank E (rowsOn M S) := by
  rw [rowsOn_product M N S b he,
    LinearMap.finrank_range_of_inj (assembleRows_injective _ _), Module.finrank_pi_fintype]
  simp

end B0194
