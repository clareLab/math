module

public import B0198.Moment.Arith.GaloisRectangle
public import B0198.Moment.Arith.DyadicModulus

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField
open scoped Classical

variable {T : Type} [Field T] [NumberField T]

theorem norm_intUnit (x : ℤˣ) : ‖(((x : ℤ)) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or x with h | h <;> simp [h]

theorem norm_double_sum_le {L : Type} [Field L] [Algebra T L] {r : ℕ}
    (ψ : Fin r → Gal(L/T) →* ℤˣ) (s : Finset (PrimeIdeal T)) (φ : PrimeIdeal T → Gal(L/T))
    (u : Fin r → ℂ) (v : PrimeIdeal T → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ p ∈ s, ‖v p‖ ≤ 1) :
    ‖∑ i, ∑ p ∈ s, u i * v p * ((((ψ i (φ p) : ℤˣ) : ℤ)) : ℂ)‖ ≤ r * s.card := by
  calc ‖∑ i, ∑ p ∈ s, u i * v p * ((((ψ i (φ p) : ℤˣ) : ℤ)) : ℂ)‖
      ≤ ∑ i, ‖∑ p ∈ s, u i * v p * ((((ψ i (φ p) : ℤˣ) : ℤ)) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin r, ∑ _p ∈ s, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        rw [norm_mul, norm_mul, norm_intUnit, mul_one]
        exact (mul_le_mul (hu i) (hv p hp) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = r * s.card := by simp

theorem one_le_absoluteDiscriminant : 1 ≤ absoluteDiscriminant T := by
  unfold absoluteDiscriminant
  have h : (NumberField.discr T) ≠ 0 := NumberField.discr_ne_zero T
  have h1 : (1 : ℤ) ≤ |NumberField.discr T| := Int.one_le_abs h
  rw [← Int.cast_abs]
  exact_mod_cast h1

theorem galoisRectangle : GaloisRectangle := by
  intro n c hc
  obtain ⟨K₁, hK₁, h⟩ := galoisRectangleDyadic n c hc
  refine ⟨K₁ * 8 ^ n * 8 ^ (40 * n * (n + 1)) + c ^ 2 * 2 ^ n, by positivity, ?_⟩
  intro T L _ _ _ _ _ hn A B C₀ hA hB hC₀ r ψ Z hψ hram hmod hdist s P φ hP hsZ hsB hr hs u v hu hv
  set e : ℝ := 20 * (n + 1 : ℝ) * (1 + C₀) with he
  set Δ := absoluteDiscriminant T with hΔ
  have hΔ1 : 1 ≤ Δ := one_le_absoluteDiscriminant
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ (1 + Real.log B) ^ n / Real.sqrt A := by
    have : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    positivity
  have hΔA : 1 ≤ (Δ * A) ^ e := Real.one_le_rpow (by nlinarith) he0
  have hB4 : 0 < B ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hB0 _
  set W := (1 + Real.log B) ^ n / Real.sqrt A + (Δ * A) ^ e / B ^ (1 / 4 : ℝ) with hW
  have htriv := norm_double_sum_le ψ s φ u v hu hv
  by_cases hBn : B ≤ 2 ^ n
  · have hB4le : B ^ (1 / 4 : ℝ) ≤ 2 ^ n := by
      calc B ^ (1 / 4 : ℝ) ≤ B ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = B := Real.rpow_one B
        _ ≤ 2 ^ n := hBn
    have hW1 : 1 / 2 ^ n ≤ W := by
      have h1 : 1 / 2 ^ n ≤ (Δ * A) ^ e / B ^ (1 / 4 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hB4]
        nlinarith
      rw [hW]
      linarith
    have hrs : (r : ℝ) * s.card ≤ c ^ 2 * A * B := by
      have h1 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
      calc (r : ℝ) * s.card ≤ (c * A) * (c * B) := mul_le_mul hr hs h1 (by positivity)
        _ = c ^ 2 * A * B := by ring
    calc _ ≤ (r : ℝ) * s.card := htriv
      _ ≤ c ^ 2 * A * B := hrs
      _ = c ^ 2 * 2 ^ n * A * B * (1 / 2 ^ n) := by field_simp
      _ ≤ c ^ 2 * 2 ^ n * A * B * W := by gcongr
      _ ≤ (K₁ * 8 ^ n * 8 ^ (40 * n * (n + 1)) + c ^ 2 * 2 ^ n) * A * B * W := by
          gcongr
          have : 0 ≤ K₁ * 8 ^ n * 8 ^ (40 * n * (n + 1)) := by positivity
          linarith
  · have hBn' : (2 : ℝ) ^ n < B := lt_of_not_ge hBn
    set D := (primesUpTo T (2 ^ n)).filter fun p => (2 : 𝓞 T) ∈ p.asIdeal with hD
    have hdy : ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal → (primeNorm p : ℝ) ≤ 2 ^ n := by
      intro p hp
      have h1 := absNorm_le_two_pow_of_dyadic hp
      have h2 : (2 : ℕ) ^ Module.finrank ℚ T ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      unfold primeNorm
      exact_mod_cast h1.trans h2
    have hDmem : ∀ p : PrimeIdeal T, (2 : 𝓞 T) ∈ p.asIdeal → p ∈ D := fun p hp =>
      Finset.mem_filter.mpr ⟨(mem_primesUpTo (by positivity) p).mpr (hdy p hp), hp⟩
    set A' := (8 : ℝ) ^ ((n : ℝ) / C₀) * A with hA'
    have h8 : 1 ≤ (8 : ℝ) ^ ((n : ℝ) / C₀) := Real.one_le_rpow (by norm_num) (by positivity)
    have h8n : (8 : ℝ) ^ ((n : ℝ) / C₀) ≤ 8 ^ n := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hAA' : A ≤ A' := le_mul_of_one_le_left hA0.le h8
    have hA'2 : 2 ≤ A' := hA.trans hAA'
    have hmod' : ∀ i, (Ideal.absNorm (rayModulus (Z i ∪ D)) : ℝ) ≤ A' ^ C₀ := by
      intro i
      have hu : Z i ∪ D = Z i ∪ (D \ Z i) := (Finset.union_sdiff_self_eq_union).symm
      rw [hu, rayModulus_union _ _ Finset.disjoint_sdiff, map_mul, Nat.cast_mul]
      have h1 := hmod i
      have h2 : (Ideal.absNorm (rayModulus (D \ Z i)) : ℝ) ≤ 8 ^ n := by
        have h3 := absNorm_rayModulus_dyadic_le (D \ Z i) fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have h4 : (8 : ℕ) ^ Module.finrank ℚ T ≤ 8 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        exact_mod_cast h3.trans h4
      have e1 : A' ^ C₀ = 8 ^ n * A ^ C₀ := by
        rw [hA', Real.mul_rpow (by positivity) hA0.le, ← Real.rpow_mul (by norm_num),
          div_mul_cancel₀ _ (by linarith), Real.rpow_natCast]
      rw [e1]
      have h0 : (0 : ℝ) ≤ Ideal.absNorm (rayModulus (Z i)) := Nat.cast_nonneg _
      calc (Ideal.absNorm (rayModulus (Z i)) : ℝ) * Ideal.absNorm (rayModulus (D \ Z i))
          ≤ A ^ C₀ * 8 ^ n := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        _ = 8 ^ n * A ^ C₀ := mul_comm _ _
    have hsZ' : ∀ p ∈ s, ∀ i, p ∉ Z i ∪ D := by
      intro p hp i hpi
      rcases Finset.mem_union.mp hpi with h1 | h1
      · exact hsZ p hp i h1
      · have h2 := hdy p (Finset.mem_filter.mp h1).2
        have h3 := (hsB p hp).1
        linarith
    have hres := h T L hn A' B C₀ hA'2 hB hC₀ r ψ (fun i => Z i ∪ D) hψ
      (fun i p hp => Finset.mem_union_right _ (hDmem p hp))
      (fun i p hp => hram i p fun h' => hp (Finset.mem_union_left _ h'))
      hmod' hdist s P φ hP hsZ' hsB (hr.trans (mul_le_mul_of_nonneg_left hAA' hc.le)) hs u v hu hv
    have hsq : (1 + Real.log B) ^ n / Real.sqrt A' ≤ (1 + Real.log B) ^ n / Real.sqrt A := by
      have : 0 ≤ (1 + Real.log B) ^ n := by
        have : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
        positivity
      apply div_le_div_of_nonneg_left this (Real.sqrt_pos.mpr hA0)
      exact Real.sqrt_le_sqrt hAA'
    have hexp8 : ((8 : ℝ) ^ ((n : ℝ) / C₀)) ^ e ≤ 8 ^ (40 * n * (n + 1)) := by
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [he]
      have hC : (0 : ℝ) < C₀ := by linarith
      have e1 : (n : ℝ) / C₀ * (20 * (n + 1 : ℝ) * (1 + C₀)) =
          20 * n * (n + 1) * ((1 + C₀) / C₀) := by field_simp
      rw [e1]
      have e2 : (1 + C₀) / C₀ ≤ 2 := by
        rw [div_le_iff₀ hC]
        linarith
      push_cast
      have : (0 : ℝ) ≤ 20 * n * (n + 1) := by positivity
      nlinarith
    have hΔA' : (Δ * A') ^ e ≤ 8 ^ (40 * n * (n + 1)) * (Δ * A) ^ e := by
      rw [show Δ * A' = (8 : ℝ) ^ ((n : ℝ) / C₀) * (Δ * A) by rw [hA']; ring,
        Real.mul_rpow (by positivity) (by nlinarith)]
      exact mul_le_mul_of_nonneg_right hexp8 (by positivity)
    have h8big : (1 : ℝ) ≤ 8 ^ (40 * n * (n + 1)) := one_le_pow₀ (by norm_num)
    have hbr : (1 + Real.log B) ^ n / Real.sqrt A' + (Δ * A') ^ e / B ^ (1 / 4 : ℝ) ≤
        8 ^ (40 * n * (n + 1)) * W := by
      rw [hW, mul_add]
      have h1 : (Δ * A') ^ e / B ^ (1 / 4 : ℝ) ≤
          8 ^ (40 * n * (n + 1)) * ((Δ * A) ^ e / B ^ (1 / 4 : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hΔA' hB4.le
      have h2 : (1 + Real.log B) ^ n / Real.sqrt A ≤
          8 ^ (40 * n * (n + 1)) * ((1 + Real.log B) ^ n / Real.sqrt A) :=
        le_mul_of_one_le_left hlogB h8big
      linarith
    have hW0 : 0 ≤ W := by rw [hW]; positivity
    calc _ ≤ K₁ * A' * B * ((1 + Real.log B) ^ n / Real.sqrt A' +
          (Δ * A') ^ e / B ^ (1 / 4 : ℝ)) := hres
      _ ≤ K₁ * (8 ^ n * A) * B * (8 ^ (40 * n * (n + 1)) * W) := by
          have hA'le : A' ≤ 8 ^ n * A := by
            rw [hA']
            exact mul_le_mul_of_nonneg_right h8n hA0.le
          have hbr0 : 0 ≤ (1 + Real.log B) ^ n / Real.sqrt A' +
              (Δ * A') ^ e / B ^ (1 / 4 : ℝ) := by
            have hl : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg (by linarith : 1 ≤ B)]
            exact add_nonneg (div_nonneg (pow_nonneg hl n) (Real.sqrt_nonneg _))
              (div_nonneg (Real.rpow_nonneg (by nlinarith) e) hB4.le)
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA'le hK₁.le)
            hB0.le) hbr hbr0 (by positivity)
      _ = K₁ * 8 ^ n * 8 ^ (40 * n * (n + 1)) * A * B * W := by ring
      _ ≤ (K₁ * 8 ^ n * 8 ^ (40 * n * (n + 1)) + c ^ 2 * 2 ^ n) * A * B * W := by
          gcongr
          have : 0 ≤ c ^ 2 * 2 ^ n := by positivity
          linarith

end B0198.Moment.Arith
