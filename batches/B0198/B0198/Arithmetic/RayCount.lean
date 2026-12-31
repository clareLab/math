module

public import B0198.Arithmetic.LogUnits

public section

namespace B0198.Arithmetic

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem RayCharacter.eq_of_rayEquivalent (χ : RayCharacter K) {I J : IntegralIdeal K}
    (h : rayEquivalent χ.modulus I J) : χ.value I.val = χ.value J.val := by
  obtain ⟨x, y, hx, hy, hx', hy', hs, he⟩ := h
  have e := congrArg χ.value he
  rwa [map_mul, map_mul, χ.principal x hx hx' (fun σ => (hs σ).1),
    χ.principal y hy hy' (fun σ => (hs σ).2), one_mul, one_mul] at e

theorem multiplesUpTo (d : IntegralIdeal K) {Y : ℝ} (hY : 0 ≤ Y) :
    (idealsUpTo K Y).filter (d ∣ ·) =
      (idealsUpTo K (Y / idealNorm d)).image (d * ·) := by
  have hd := idealNorm_pos d
  ext I
  rw [Finset.mem_filter, mem_idealsUpTo hY, Finset.mem_image]
  constructor
  · rintro ⟨h, J, rfl⟩
    refine ⟨J, (mem_idealsUpTo (div_nonneg hY hd.le) J).mpr ?_, rfl⟩
    rwa [le_div_iff₀ hd, mul_comm, ← idealNorm_mul]
  · rintro ⟨J, h, rfl⟩
    refine ⟨?_, dvd_mul_right _ _⟩
    rw [idealNorm_mul, mul_comm, ← le_div_iff₀ hd]
    exact (mem_idealsUpTo (div_nonneg hY hd.le) J).mp h

theorem squareDivisor_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ), 0 ≤ Y → ∀ d : IntegralIdeal K,
    (((idealsUpTo K Y).filter (d ^ 2 ∣ ·)).card : ℝ) ≤ C * Y / idealNorm d ^ 2 := by
  obtain ⟨C, hC, h⟩ := idealCount_linear_bound K
  refine ⟨C, hC, fun Y hY d => ?_⟩
  rw [multiplesUpTo _ hY]
  refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
  rw [sq d, idealNorm_mul, ← sq, mul_div_assoc]
  exact h _ (div_nonneg hY (sq_nonneg _))

theorem squareDivisor_union_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ), 0 ≤ Y → ∀ s : Finset (IntegralIdeal K),
    (((idealsUpTo K Y).filter (fun I => ∃ d ∈ s, d ^ 2 ∣ I)).card : ℝ) ≤
      C * Y * ∑ d ∈ s, (idealNorm d ^ 2)⁻¹ := by
  obtain ⟨C, hC, h⟩ := squareDivisor_bound K
  refine ⟨C, hC, fun Y hY s => ?_⟩
  let f := fun d : IntegralIdeal K => (idealsUpTo K Y).filter (d ^ 2 ∣ ·)
  have he : (idealsUpTo K Y).filter (fun I => ∃ d ∈ s, d ^ 2 ∣ I) = s.biUnion f := by
    ext I
    simp [f, and_left_comm, ← exists_and_left]
  rw [he, Finset.mul_sum]
  refine (Nat.cast_le.mpr (Finset.card_biUnion_le : (s.biUnion f).card ≤ _)).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun d _ => by rw [← div_eq_mul_inv]; exact h Y hY d

end B0198.Arithmetic
