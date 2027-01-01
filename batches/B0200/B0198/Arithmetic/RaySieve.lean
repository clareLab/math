module

public import B0198.Arithmetic.PrimeSquares

public section

namespace B0198.Arithmetic

open Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {m J : IntegralIdeal K} {s : Finset (PrimeIdeal K)} {p : PrimeIdeal K}

theorem rayClass_preimage [Finite (RayClass m)] (hj : IsCoprime J.val m.val)
    {d : IntegralIdeal K} (hd : IsCoprime d.val m.val) :
    ∃ L : IntegralIdeal K, IsCoprime L.val m.val ∧ rayEquivalent m (L * d) J := by
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective (mulRayClass_injective hd)
    (classOfIdeal _ _ hj)
  refine ⟨representative c, representative_coprime c, ?_⟩
  unfold mulRayClass at hc
  rwa [classOfIdeal_eq] at hc

theorem rayCount_square [Finite (RayClass m)] (hj : IsCoprime J.val m.val)
    (hp : p ∉ s) (hc : IsCoprime p.asIdeal m.val) :
    ∃ L : IntegralIdeal K, IsCoprime L.val m.val ∧ ∀ Y : ℝ, 0 ≤ Y →
      rayCount m J (avoidsSquares s) Y = rayCount m J (avoidsSquares (insert p s)) Y +
        rayCount m L (avoidsSquares s) (Y / primeNorm p ^ 2) := by
  let d := integralPrime p ^ 2
  have hd : IsCoprime d.val m.val := by
    unfold d
    rw [sq, Submonoid.coe_mul]
    exact hc.mul_left hc
  obtain ⟨L, hl, he⟩ := rayClass_preimage hj hd
  refine ⟨L, hl, fun Y hy => ?_⟩
  let t (J : IntegralIdeal K) (s : Finset (PrimeIdeal K)) (Y : ℝ) :=
    (idealsUpTo K Y).filter fun I => avoidsSquares s I ∧ rayEquivalent m I J
  have hn : idealNorm d = primeNorm p ^ 2 := by
    unfold d
    rw [sq, idealNorm_mul, sq]
    rfl
  have ha : ((t J s Y).filter fun I => ¬ d ∣ I) = t J (insert p s) Y := by
    ext I
    simp only [t, mem_filter, avoidsSquares_insert, d]
    tauto
  have hb : ((t J s Y).filter fun I => d ∣ I) =
      (t L s (Y / primeNorm p ^ 2)).image (· * d) := by
    ext I
    rw [mem_filter, mem_image]
    have hi (A : IntegralIdeal K) :
        A * d ∈ t J s Y ↔ A ∈ t L s (Y / primeNorm p ^ 2) := by
      have hh : rayEquivalent m (A * d) J ↔ rayEquivalent m A L :=
        ⟨fun h => (rayEquivalent.mul_cancel d).mp (h.trans he.symm),
          fun h => ((rayEquivalent.mul_cancel d).mpr h).trans he⟩
      simp only [t, mem_filter, hh, mem_idealsUpTo hy, idealNorm_mul, hn,
        mem_idealsUpTo (div_nonneg hy (sq_nonneg (primeNorm p))),
        le_div_iff₀ (pow_pos (primeNorm_pos p) 2)]
      rw [show d = integralPrime p ^ 2 from rfl, avoidsSquares_mul hp]
    constructor
    · rintro ⟨hi', A, rfl⟩
      rw [mul_comm] at hi' ⊢
      exact ⟨A, (hi A).mp hi', rfl⟩
    · rintro ⟨A, hA, rfl⟩
      exact ⟨(hi A).mpr hA, dvd_mul_left _ _⟩
  have h := card_filter_add_card_filter_not (s := t J s Y) (fun I => d ∣ I)
  rw [ha, hb, card_image_of_injective _ (mul_left_injective d), add_comm] at h
  unfold rayCount
  rw [← Nat.cast_add]
  exact congrArg Nat.cast h.symm

end B0198.Arithmetic
