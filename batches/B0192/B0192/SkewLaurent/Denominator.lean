module

public import B0192.Hughes.UnitClosure

public section

namespace B0192.SkewLaurentPolynomial

variable {E D : Type*} [DivisionRing E] [DivisionRing D] {σ : RingAut E}
  (f : SkewLaurentPolynomial E σ →+* D) (hf : Function.Injective f)

include hf

theorem exists_left_denominator {x : D} (hx : x ∈ Subfield.closure (Set.range f)) :
    ∃ a b, f a ≠ 0 ∧ f a * x = f b := by
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact ⟨1, b, by simp, by simp⟩
  | one => exact ⟨1, 1, by simp, by simp⟩
  | neg x _ ih =>
    obtain ⟨a, b, ha, he⟩ := ih
    exact ⟨a, -b, ha, by rw [mul_neg, he, map_neg]⟩
  | inv x _ ih =>
    by_cases h : x = 0
    · exact ⟨1, 0, by simp, by simp [h]⟩
    obtain ⟨a, b, ha, he⟩ := ih
    exact ⟨b, a, he ▸ mul_ne_zero ha h, by rw [← he, mul_inv_cancel_right₀ h]⟩
  | add x y _ _ ih ik =>
    obtain ⟨a, b, ha, he⟩ := ih
    obtain ⟨c, d, hc, hg⟩ := ik
    obtain ⟨p, q, hq, hp⟩ := ore_condition a ((map_ne_zero_iff f hf).mp hc)
    refine ⟨q * a, q * b + p * d, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero ((map_ne_zero_iff f hf).mpr hq) ha
    · rw [mul_add, map_add]
      congr 1
      · rw [map_mul, mul_assoc, he, map_mul]
      · rw [hp, map_mul, mul_assoc, hg, map_mul]
  | mul x y _ _ ih ik =>
    obtain ⟨a, b, ha, he⟩ := ih
    obtain ⟨c, d, hc, hg⟩ := ik
    obtain ⟨p, q, hq, hp⟩ := ore_condition b ((map_ne_zero_iff f hf).mp hc)
    refine ⟨q * a, p * d, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero ((map_ne_zero_iff f hf).mpr hq) ha
    · rw [← mul_assoc, map_mul, mul_assoc (f q) (f a) x, he, ← map_mul, hp, map_mul,
        mul_assoc, hg, map_mul]

theorem exists_common_left_denominator {ι : Type*} (s : Finset ι) (x : ι → D)
    (hx : ∀ i, x i ∈ Subfield.closure (Set.range f)) :
    ∃ a, f a ≠ 0 ∧ ∀ i ∈ s, ∃ b, f a * x i = f b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨c, d, hc, hd⟩ := exists_left_denominator f hf (hx i)
    obtain ⟨p, q, hq, hp⟩ := ore_condition a ((map_ne_zero_iff f hf).mp hc)
    refine ⟨q * a, ?_, fun j hj => ?_⟩
    · rw [map_mul]
      exact mul_ne_zero ((map_ne_zero_iff f hf).mpr hq) ha
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨p * d, by rw [hp, map_mul, mul_assoc, hd, map_mul]⟩
    obtain ⟨b, hb⟩ := h j hj
    exact ⟨q * b, by rw [map_mul, mul_assoc, hb, map_mul]⟩

end B0192.SkewLaurentPolynomial
