module

public import SelbergDefinitions.FixedPoint.Local
public import SelbergOrthogonality.FixedPoint.Majorant

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.FixedPoint

theorem sum_divisorsAntidiagonal_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ x ∈ (p ^ k).divisorsAntidiagonal, f x.1 x.2 =
      ∑ x ∈ antidiagonal k, f (p ^ x.1) (p ^ x.2) := by
  have hinj : Function.Injective (fun i : ℕ => p ^ i) := Nat.pow_right_injective hp.two_le
  let ι : ℕ ↪ ℕ := ⟨fun i => p ^ i, hinj⟩
  have hset : (p ^ k).divisorsAntidiagonal = (antidiagonal k).map (.prodMap ι ι) := by
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_map,
      Function.Embedding.coe_prodMap, Prod.exists, Prod.map_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, -⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro b hab)
      refine ⟨i, k - i, Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl, ?_⟩
      have h1 : p ^ i * p ^ (k - i) = p ^ k := by rw [← pow_add]; congr 1; omega
      exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) (h1.trans hab.symm))
    · rintro ⟨i, j, hij, rfl, rfl⟩
      refine ⟨?_, pow_ne_zero _ hp.ne_zero⟩
      change p ^ i * p ^ j = p ^ k
      rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
  rw [hset, Finset.sum_map]
  rfl

theorem eulerCoeff_mul {P P' : ℕ → PowerSeries ℂ}
    (h1 : ∀ p : ℕ, p.Prime → PowerSeries.constantCoeff (P p) = 1)
    (h1' : ∀ p : ℕ, p.Prime → PowerSeries.constantCoeff (P' p) = 1) :
    eulerCoeff P * eulerCoeff P' = eulerCoeff (fun p => P p * P' p) := by
  have hm := (Boundary.eulerCoeff_isMultiplicative P).mul (Boundary.eulerCoeff_isMultiplicative P')
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hm _
    (Boundary.eulerCoeff_isMultiplicative _)).mpr ?_
  intro p k hp
  have h1'' : PowerSeries.constantCoeff (P p * P' p) = 1 := by
    rw [map_mul, h1 p hp, h1' p hp, one_mul]
  rw [Boundary.eulerCoeff_prime_pow _ hp h1'' k, PowerSeries.coeff_mul, ArithmeticFunction.mul_apply,
    sum_divisorsAntidiagonal_prime_pow hp k (fun a b => eulerCoeff P a * eulerCoeff P' b)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Boundary.eulerCoeff_prime_pow _ hp (h1 p hp), Boundary.eulerCoeff_prime_pow _ hp (h1' p hp)]

theorem constantCoeff_signed (ε : ℤˣ) (A : PowerSeries ℂ) :
    PowerSeries.constantCoeff (signed ε A) = PowerSeries.constantCoeff A := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, signed, PowerSeries.coeff_rescale]
  simp

variable {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ : ℕ}

theorem constantCoeff_initFactor (hS : IsLocalData d S C₀ L₀) (ε : ℕ → ℤˣ) {p : ℕ}
    (hp : p.Prime) : PowerSeries.constantCoeff (initFactor S ε p) = 1 := by
  rw [initFactor, PowerSeries.constantCoeff_inv, constantCoeff_signed, hS.constA p hp, inv_one]

theorem constantCoeff_corrFactor (hS : IsLocalData d S C₀ L₀) {L : ℕ} (hL : L₀ ≤ L)
    (ε : ℕ → ℤˣ) {c : ℕ → ℂ} (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p)) {p : ℕ}
    (hp : p.Prime) : PowerSeries.constantCoeff (corrFactor S L ε c p) = 1 := by
  unfold corrFactor
  split_ifs with h
  · simp
  · rw [map_mul, PowerSeries.constantCoeff_inv, constantCoeff_signed, hS.constA p hp,
      hS.constQ _ _ _ hp (hL.trans (not_lt.mp h)) (hc p hp (not_lt.mp h)), inv_one, one_mul]

theorem localCoeff_eq_mul (hS : IsLocalData d S C₀ L₀) {L : ℕ} (hL : L₀ ≤ L) (ε : ℕ → ℤˣ)
    {c : ℕ → ℂ} (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p)) :
    localCoeff S L ε c = eulerCoeff (initFactor S ε) * eulerCoeff (corrFactor S L ε c) := by
  rw [eulerCoeff_mul (fun p hp => constantCoeff_initFactor hS ε hp)
    (fun p hp => constantCoeff_corrFactor hS hL ε hc hp), localCoeff]
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [eulerCoeff_eq_prod _ hn, eulerCoeff_eq_prod _ hn]
  refine Finset.prod_congr rfl fun p hpn => ?_
  have hp := Nat.prime_of_mem_primeFactors hpn
  congr 1
  unfold initFactor corrFactor
  have hA : PowerSeries.constantCoeff (signed (ε p) (S.A0 p)) ≠ 0 := by
    rw [constantCoeff_signed, hS.constA p hp]
    exact one_ne_zero
  split_ifs with h
  · rw [mul_one]
  · rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hA, one_mul]

theorem coeff_corrFactor_one (hS : IsLocalData d S C₀ L₀) {L : ℕ} (hL : L₀ ≤ L) (ε : ℕ → ℤˣ)
    {c : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hpL : L ≤ p) (hc : Admissible p (c p)) :
    PowerSeries.coeff 1 (corrFactor S L ε c p) = c p := by
  unfold corrFactor
  rw [ite_eq_right (not_lt.mpr hpL)]
  exact hS.linear _ _ _ hp (hL.trans hpL) hc

theorem admissible_zero (p : ℕ) : Admissible p 0 := by
  unfold Admissible
  rw [norm_zero]
  exact div_nonneg zero_le_one (Real.log_natCast_nonneg p)

theorem coeff_corrFactor_sub (hS : IsLocalData d S C₀ L₀) {L : ℕ} (hL : L₀ ≤ L) (ε : ℕ → ℤˣ)
    {c c' : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hpL : L ≤ p) (hc : Admissible p (c p))
    (hc' : Admissible p (c' p)) {k : ℕ} (hk : 2 ≤ k) :
    ‖PowerSeries.coeff k (corrFactor S L ε c p) - PowerSeries.coeff k (corrFactor S L ε c' p)‖ ≤
      (C₀ * (1 + Real.log p) ^ C₀) ^ k * ‖c p - c' p‖ := by
  unfold corrFactor
  rw [ite_eq_right (not_lt.mpr hpL), ite_eq_right (not_lt.mpr hpL)]
  exact hS.lipschitz _ _ _ _ hp (hL.trans hpL) hc hc' k hk

theorem coeff_corrFactor_le (hS : IsLocalData d S C₀ L₀) {L : ℕ} (hL : L₀ ≤ L) (ε : ℕ → ℤˣ)
    {c : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hpL : L ≤ p) (hc : Admissible p (c p))
    {k : ℕ} (hk : 2 ≤ k) :
    ‖PowerSeries.coeff k (corrFactor S L ε c p)‖ ≤ (C₀ * (1 + Real.log p) ^ C₀) ^ k * ‖c p‖ := by
  have h := coeff_corrFactor_sub hS hL ε (c' := fun _ => 0) hp hpL hc (admissible_zero p) hk
  have h0 : PowerSeries.coeff k (corrFactor S L ε (fun _ => 0) p) = 0 := by
    unfold corrFactor
    rw [ite_eq_right (not_lt.mpr hpL), hS.zero _ _ hp (hL.trans hpL), PowerSeries.mul_inv_cancel]
    · rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
    · rw [constantCoeff_signed, hS.constA p hp]
      exact one_ne_zero
  rw [h0, sub_zero, sub_zero] at h
  exact h

theorem locmaj_eq_of_two_le {C C0 θ : ℝ} {L p k : ℕ} (hp : 1 ≤ p) (hpL : L ≤ p) (hk : 2 ≤ k) :
    locmaj C C0 θ L p k = (C * (1 + Real.log p) ^ C0) ^ k := by
  unfold locmaj mloc
  rw [ite_eq_right (not_lt.mpr hpL), ite_eq_right (by omega), mul_pow]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have e : ((p : ℝ) ^ θ) ^ k = (p : ℝ) ^ (θ * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  rw [e, mul_comm, mul_assoc, ← Real.rpow_add hp0]
  simp

theorem locmaj_one {C C0 θ : ℝ} {L p : ℕ} (hpL : L ≤ p) :
    locmaj C C0 θ L p 1 = (p : ℝ) ^ (-θ) * (C * Real.log p ^ (-3 : ℝ)) := by
  unfold locmaj mloc
  rw [ite_eq_right (not_lt.mpr hpL), ite_eq_left rfl, Nat.cast_one, mul_one]

theorem locmaj_nonneg {C C0 θ : ℝ} {L p k : ℕ} (hC : 0 ≤ C) : 0 ≤ locmaj C C0 θ L p k :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mloc_nonneg hC _ _)

theorem growth_le {C C₀ : ℝ} (hC : |C₀| ≤ C) (p k : ℕ) :
    |(C₀ * (1 + Real.log p) ^ C₀) ^ k| ≤ (C * (1 + Real.log p) ^ |C₀|) ^ k := by
  have hl : (1 : ℝ) ≤ 1 + Real.log p := by linarith [Real.log_natCast_nonneg p]
  calc |(C₀ * (1 + Real.log p) ^ C₀) ^ k| = |C₀ * (1 + Real.log p) ^ C₀| ^ k := abs_pow _ _
    _ = (|C₀| * (1 + Real.log p) ^ C₀) ^ k := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    _ ≤ (C * (1 + Real.log p) ^ |C₀|) ^ k := by
        apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
        exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hl (le_abs_self _))
          (Real.rpow_nonneg (by linarith) _) ((abs_nonneg _).trans hC)

theorem corrFactor_bound (hS : IsLocalData d S C₀ L₀) {L : ℕ} (hL : L₀ ≤ L) (ε : ℕ → ℤˣ)
    {C θ : ℝ} (hC : |C₀| ≤ C) {c : ℕ → ℂ}
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p))
    (hcb : ∀ p : ℕ, p.Prime → L ≤ p → ‖c p‖ ≤ locmaj C |C₀| θ L p 1)
    (h1 : ∀ p : ℕ, p.Prime → L ≤ p → locmaj C |C₀| θ L p 1 ≤ 1)
    (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    ‖PowerSeries.coeff k (corrFactor S L ε c p)‖ ≤ locmaj C |C₀| θ L p k := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  by_cases hpL : p < L
  · unfold corrFactor
    rw [ite_eq_left hpL, PowerSeries.coeff_one, ite_eq_right (by omega), norm_zero]
    exact locmaj_nonneg hC0
  rw [not_lt] at hpL
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    rw [coeff_corrFactor_one hS hL ε hp hpL (hc p hp hpL)]
    exact hcb p hp hpL
  · rw [locmaj_eq_of_two_le hp.one_lt.le hpL hk2]
    refine (coeff_corrFactor_le hS hL ε hp hpL (hc p hp hpL) hk2).trans ?_
    have hcp : ‖c p‖ ≤ 1 := (hcb p hp hpL).trans (h1 p hp hpL)
    calc (C₀ * (1 + Real.log p) ^ C₀) ^ k * ‖c p‖
        ≤ |(C₀ * (1 + Real.log p) ^ C₀) ^ k| * ‖c p‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |(C₀ * (1 + Real.log p) ^ C₀) ^ k| * 1 := mul_le_mul_of_nonneg_left hcp (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact growth_le hC p k

theorem corrFactor_sub_bound (hS : IsLocalData d S C₀ L₀) {L : ℕ} (hL : L₀ ≤ L) (ε : ℕ → ℤˣ)
    {C θ D : ℝ} (hC : |C₀| ≤ C) (hD : 0 ≤ D) {c c' : ℕ → ℂ}
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p))
    (hc' : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c' p))
    (hcc : ∀ p : ℕ, p.Prime → L ≤ p → ‖c p - c' p‖ ≤ D * locmaj C |C₀| θ L p 1)
    (h1 : ∀ p : ℕ, p.Prime → L ≤ p → locmaj C |C₀| θ L p 1 ≤ 1)
    (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    ‖PowerSeries.coeff k (corrFactor S L ε c p) - PowerSeries.coeff k (corrFactor S L ε c' p)‖ ≤
      D * locmaj C |C₀| θ L p k := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  by_cases hpL : p < L
  · unfold corrFactor
    rw [ite_eq_left hpL, ite_eq_left hpL, sub_self, norm_zero]
    exact mul_nonneg hD (locmaj_nonneg hC0)
  rw [not_lt] at hpL
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    rw [coeff_corrFactor_one hS hL ε hp hpL (hc p hp hpL),
      coeff_corrFactor_one hS hL ε hp hpL (hc' p hp hpL)]
    exact hcc p hp hpL
  · rw [locmaj_eq_of_two_le hp.one_lt.le hpL hk2]
    refine (coeff_corrFactor_sub hS hL ε hp hpL (hc p hp hpL) (hc' p hp hpL) hk2).trans ?_
    have hcp : ‖c p - c' p‖ ≤ D := by
      have := hcc p hp hpL
      have h1' := h1 p hp hpL
      nlinarith [locmaj_nonneg (C := C) (C0 := |C₀|) (θ := θ) (L := L) (p := p) (k := 1) hC0]
    have hg := growth_le hC p k (C₀ := C₀)
    calc (C₀ * (1 + Real.log p) ^ C₀) ^ k * ‖c p - c' p‖
        ≤ |(C₀ * (1 + Real.log p) ^ C₀) ^ k| * ‖c p - c' p‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |(C₀ * (1 + Real.log p) ^ C₀) ^ k| * D := mul_le_mul_of_nonneg_left hcp (abs_nonneg _)
      _ ≤ (C * (1 + Real.log p) ^ |C₀|) ^ k * D := mul_le_mul_of_nonneg_right hg hD
      _ = D * (C * (1 + Real.log p) ^ |C₀|) ^ k := mul_comm _ _

end Selberg.FixedPoint
