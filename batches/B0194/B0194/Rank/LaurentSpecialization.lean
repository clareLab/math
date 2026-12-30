module

public import B0194.Rank.CoefficientSpecialization
public import B0194.Rank.LaurentCoefficient

@[expose] public noncomputable section

namespace B0194

variable {G E D : Type*} [Group G] [DivisionRing E] [DivisionRing D]
  {φ : MonoidAlgebra E G →+* D} {H : Subgroup G} {χ : H →* Multiplicative ℤ}
  {x : D} {X : ℤ → D}

def laurentShift (X : ℤ → D) (a : ℕ) := shiftedPowerSeries X (-(a : ℤ))

theorem laurentShift_coeff (a n : ℕ) :
    PowerSeries.coeff n (laurentShift X a) = X (-(a : ℤ) + n) :=
  PowerSeries.coeff_mk n (fun i => X (-(a : ℤ) + i))

theorem laurentShift_add (a b : ℕ) (h : ∀ i, i < -(a : ℤ) → X i = 0) :
    laurentShift X (a + b) = PowerSeries.X ^ b * laurentShift X a := by
  apply PowerSeries.ext
  intro i
  rw [laurentShift_coeff, PowerSeries.coeff_X_pow_mul', laurentShift_coeff]
  split
  · congr 1
    omega
  · exact h _ (by omega)

theorem laurentShift_mul {Y : ℤ → D} (a b : ℕ)
    (hx : ∀ i, i < -(a : ℤ) → X i = 0) (hy : ∀ i, i < -(b : ℤ) → Y i = 0) :
    laurentShift (laurentProduct X Y a b) (a + b) =
      laurentShift X a * laurentShift Y b := by
  have he := laurentProduct_shiftCoefficients (laurentShift X a) (laurentShift Y b)
    (-(a : ℤ)) (-(b : ℤ)) a b le_rfl le_rfl
  unfold laurentShift at he
  rw [shiftCoefficients_shiftedPowerSeries X _ hx, shiftCoefficients_shiftedPowerSeries Y _ hy,
    ← neg_add, ← Nat.cast_add] at he
  apply PowerSeries.ext
  intro i
  rw [laurentShift_coeff, he, shiftCoefficients_apply]
  rfl

theorem regularAtOne_X_pow (n : ℕ) : RegularAtOne ((PowerSeries.X : PowerSeries D) ^ n) 1 := by
  simpa [evaluationAtOne_X] using RegularAtOne.polynomial ((Polynomial.X : Polynomial D) ^ n)

theorem regularAtOne_laurentShift {a b : ℕ}
    (ha : ∀ i, i < -(a : ℤ) → X i = 0) (hb : ∀ i, i < -(b : ℤ) → X i = 0)
    (h : RegularAtOne (laurentShift X a) x) : RegularAtOne (laurentShift X b) x := by
  have he := (regularAtOne_X_pow b).mul h
  rw [one_mul, ← laurentShift_add a b ha, add_comm a b, laurentShift_add b a hb] at he
  obtain ⟨p, q, hq, hp, hx⟩ := he
  refine ⟨p, Polynomial.X ^ a * q, ?_, ?_, ?_⟩
  · simpa [evaluationAtOne_X] using hq
  · rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, ← mul_assoc,
      ← PowerSeries.X_pow_mul, hp]
  · simpa [evaluationAtOne_X] using hx

theorem LaurentEvaluation.regularAtOne (h : LaurentEvaluation φ χ x X)
    (n : ℕ) (hn : ∀ i, i < -(n : ℤ) → X i = 0) : RegularAtOne (laurentShift X n) x := by
  induction h generalizing n with
  | monomial g a =>
    let d := (χ g).toAdd
    let y := φ (MonoidAlgebra.single g.val a)
    have he : laurentShift (fun i => if i = d then y else 0) d.natAbs =
        PowerSeries.X ^ (d + d.natAbs).toNat * PowerSeries.C y := by
      apply PowerSeries.ext
      intro i
      rw [laurentShift_coeff, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow]
      split_ifs <;> first | (exfalso; omega) | simp
    refine regularAtOne_laurentShift (a := d.natAbs)
      (fun i hi => ite_eq_right (by change i ≠ d; omega)) hn ?_
    rw [he]
    simpa [evaluationAtOne_C] using
      (regularAtOne_X_pow (d + d.natAbs).toNat).mul
        (RegularAtOne.polynomial (Polynomial.C y))
  | @add x y X Y hx hy ih ij =>
    obtain ⟨a, ha⟩ := hx.boundedBelow
    obtain ⟨b, hb⟩ := hy.boundedBelow
    have hu (i : ℤ) (hi : i < -(↑(a + b : ℕ) : ℤ)) : X i = 0 := ha i (by omega)
    have hv (i : ℤ) (hi : i < -(↑(a + b : ℕ) : ℤ)) : Y i = 0 := hb i (by omega)
    refine regularAtOne_laurentShift (a := a + b) (fun i hi => ?_) hn ?_
    · rw [Pi.add_apply, hu i hi, hv i hi, add_zero]
    have he : laurentShift (X + Y) (a + b) =
        laurentShift X (a + b) + laurentShift Y (a + b) := by
      ext
      rw [map_add, laurentShift_coeff, laurentShift_coeff, laurentShift_coeff, Pi.add_apply]
    rw [he]
    exact (ih _ hu).add (ij _ hv)
  | @mul x y X Y a b _ _ ha hb ih ij =>
    have ht (i : ℤ) (hi : i < -(↑(a + b : ℕ) : ℤ)) : laurentProduct X Y a b i = 0 := by
      simp only [laurentProduct, Finset.Icc_eq_empty (show ¬ -(b : ℤ) ≤ i + a by omega),
        Finset.sum_empty]
    refine regularAtOne_laurentShift ht hn ?_
    change RegularAtOne (laurentShift (laurentProduct X Y a b) (a + b)) (x * y)
    rw [laurentShift_mul a b ha hb]
    exact (ih a ha).mul (ij b hb)
  | @inv x y X Y a b _ hxy hyx ha hb he ih =>
    have hm : laurentShift X a * laurentShift Y b = PowerSeries.X ^ (a + b) := by
      rw [← laurentShift_mul a b ha hb]
      apply PowerSeries.ext
      intro i
      rw [laurentShift_coeff, PowerSeries.coeff_X_pow]
      unfold laurentProduct
      rw [he]
      split_ifs <;> first | rfl | omega
    exact regularAtOne_laurentShift hb hn ((ih a ha).inverse hxy hyx _ hm)

theorem LaurentEvaluation.mem_subfield (h : LaurentEvaluation φ χ x X)
    (K : Subfield D) (hk : ∀ i, X i ∈ K) : x ∈ K := by
  obtain ⟨n, hn⟩ := h.boundedBelow
  exact (h.regularAtOne n hn).mem_subfield K fun i => by rw [laurentShift_coeff]; exact hk _

end B0194
