module

public import SelbergOrthogonality.FixedPoint.Local
public import SelbergOrthogonality.SignBlockMoments
public import SelbergOrthogonality.MainFinish.Selberg
public import SelbergOrthogonality.Prescription.Local

@[expose] public section

noncomputable section

open Finset PowerSeries Real

namespace Selberg.FixedPoint

def toSign (εb : ℕ → Bool) (p : ℕ) : ℤˣ := if εb p then 1 else -1

theorem toSign_coe (εb : ℕ → Bool) (p : ℕ) :
    (((toSign εb p : ℤˣ) : ℤ) : ℂ) = ((signValue (εb p) : ℝ) : ℂ) := by
  unfold toSign signValue
  split_ifs <;> simp

theorem euler_congr {P P' : ℕ → PowerSeries ℂ} (h : ∀ p : ℕ, p.Prime → P p = P' p) :
    eulerCoeff P = eulerCoeff P' := by
  ext n
  by_cases hn : n = 0
  · subst hn
    simp
  rw [Boundary.eulerCoeff_apply_of_ne_zero _ hn, Boundary.eulerCoeff_apply_of_ne_zero _ hn]
  refine Finsupp.prod_congr fun p hp => ?_
  rw [h p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))]

theorem rescale_inv' (u : ℂ) {A : PowerSeries ℂ} (h0 : constantCoeff A ≠ 0) :
    (rescale u A)⁻¹ = rescale u A⁻¹ := by
  have h1 : constantCoeff (rescale u A) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply]
    exact h0
  rw [eq_comm, eq_inv_iff_mul_eq_one h1, ← map_mul, PowerSeries.inv_mul_cancel A h0, map_one]

theorem eulerCoeff_rescale (P : ℕ → PowerSeries ℂ) (εb : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    eulerCoeff (fun p => rescale ((signValue (εb p) : ℝ) : ℂ) (P p)) n =
      signedKernel εb n • eulerCoeff P n := by
  rw [Boundary.eulerCoeff_apply_of_ne_zero _ hn.ne', Boundary.eulerCoeff_apply_of_ne_zero _ hn.ne',
    signedKernel_eq_prime_power_product εb hn, Complex.real_smul]
  simp only [coeff_rescale]
  rw [Finsupp.prod, Finsupp.prod, Nat.support_factorization, Finset.prod_mul_distrib]
  push_cast
  rfl

theorem initCoeff_signed {S : LocalData} (hS : ∀ p : ℕ, p.Prime → constantCoeff (S.A0 p) = 1)
    (εb : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    eulerCoeff (initFactor S (toSign εb)) n =
      signedKernel εb n • eulerCoeff (fun p => (S.A0 p)⁻¹) n := by
  rw [← eulerCoeff_rescale _ εb hn]
  congr 1
  refine euler_congr fun p hp => ?_
  unfold initFactor signed
  rw [toSign_coe, rescale_inv' _ (by rw [hS p hp]; exact one_ne_zero)]

theorem invCoeff_signed (S : LocalData) (εb : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    eulerCoeff (fun p => signed (toSign εb p) (S.A0 p)) n =
      signedKernel εb n • eulerCoeff (fun p => S.A0 p) n := by
  rw [← eulerCoeff_rescale _ εb hn]
  congr 1
  refine euler_congr fun p _ => ?_
  unfold signed
  rw [toSign_coe]

theorem init_mul_inv {S : LocalData} (hS : ∀ p : ℕ, p.Prime → constantCoeff (S.A0 p) = 1)
    (ε : ℕ → ℤˣ) :
    eulerCoeff (initFactor S ε) * eulerCoeff (fun p => signed (ε p) (S.A0 p)) = 1 := by
  have hc : ∀ p : ℕ, p.Prime → constantCoeff (signed (ε p) (S.A0 p)) = 1 := fun p hp => by
    rw [constantCoeff_signed, hS p hp]
  rw [eulerCoeff_mul (fun p hp => by
      unfold initFactor
      rw [PowerSeries.constantCoeff_inv, hc p hp, inv_one]) hc]
  have h1 : eulerCoeff (fun p => initFactor S ε p * signed (ε p) (S.A0 p)) =
      eulerCoeff (fun _ => 1) := euler_congr fun p hp => by
    unfold initFactor
    exact PowerSeries.inv_mul_cancel _ (by rw [hc p hp]; exact one_ne_zero)
  rw [h1]
  ext n
  by_cases hn : n = 0
  · subst hn
    simp
  rw [Boundary.eulerCoeff_apply_of_ne_zero _ hn]
  by_cases h1 : n = 1
  · subst h1
    simp
  rw [ArithmeticFunction.one_apply_ne h1]
  refine Finset.prod_eq_zero (i := n.minFac) ?_ ?_
  · rw [Nat.support_factorization]
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1, Nat.minFac_dvd n, hn⟩
  · change coeff (n.factorization n.minFac) (1 : PowerSeries ℂ) = 0
    rw [coeff_one]
    exact ite_eq_right_iff.mpr fun h => absurd h
      (Nat.Prime.factorization_pos_of_dvd (Nat.minFac_prime h1) hn (Nat.minFac_dvd n)).ne'

theorem euler_poly_bound {P : ℕ → PowerSeries ℂ} {B K δ : ℝ} (hB : 1 ≤ B) (hK : 0 ≤ K)
    (hpp : ∀ p : ℕ, p.Prime → ∀ l : ℕ, 1 ≤ l →
      ‖coeff l (P p)‖ ≤ B * (1 + (l : ℝ)) ^ K * ((p : ℝ) ^ l) ^ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ‖eulerCoeff P n‖ ≤ C * (n : ℝ) ^ (δ + ε) := by
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = K + Real.logb 2 B := ⟨_, rfl⟩
  have hlb : 0 ≤ Real.logb 2 B := Real.logb_nonneg (by norm_num) hB
  have hD : 0 ≤ D := hDd ▸ add_nonneg hK hlb
  have hpp' : ∀ p : ℕ, p.Prime → ∀ l : ℕ, 1 ≤ l →
      ‖coeff l (P p)‖ ≤ (1 + (l : ℝ)) ^ D * ((p : ℝ) ^ l) ^ δ := by
    intro p hp l hl
    have hl1 : (2 : ℝ) ≤ 1 + l := by
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    have hBl : B ≤ (1 + (l : ℝ)) ^ Real.logb 2 B := by
      calc B = (2 : ℝ) ^ Real.logb 2 B :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
        _ ≤ _ := rpow_le_rpow (by norm_num) hl1 hlb
    calc ‖coeff l (P p)‖ ≤ B * (1 + (l : ℝ)) ^ K * ((p : ℝ) ^ l) ^ δ := hpp p hp l hl
      _ ≤ (1 + (l : ℝ)) ^ Real.logb 2 B * (1 + (l : ℝ)) ^ K * ((p : ℝ) ^ l) ^ δ := by gcongr
      _ = _ := by rw [← rpow_add (by linarith), hDd, add_comm K]
  obtain ⟨B', hB', hdiv⟩ := divisor_bound (ε := ε / (D + 1)) (by positivity)
  refine ⟨B' ^ D, by positivity, fun n hn0 => ?_⟩
  have hn := hn0.ne'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (1 + (n.factorization p : ℝ)) := by
    rw [Nat.card_divisors hn]
    push_cast
    exact prod_congr rfl fun _ _ => add_comm _ _
  have hself : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have hprod : ‖eulerCoeff P n‖ ≤ (n.divisors.card : ℝ) ^ D * (n : ℝ) ^ δ := by
    rw [MainFinish.eulerCoeff_norm_eq _ hn, hcard, hself,
      ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity),
      ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp =>
      hpp' p (Nat.prime_of_mem_primeFactors hp) _
        ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
          (Nat.dvd_of_mem_primeFactors hp))
  refine hprod.trans ?_
  have hεD : ε / (D + 1) * D ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc (n.divisors.card : ℝ) ^ D * (n : ℝ) ^ δ
      ≤ (B' * (n : ℝ) ^ (ε / (D + 1))) ^ D * (n : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) (hdiv n) hD) (by positivity)
    _ = B' ^ D * (n : ℝ) ^ (ε / (D + 1) * D + δ) := by
        rw [mul_rpow hB'.le (by positivity), ← rpow_mul (by positivity), mul_assoc,
          ← rpow_add (by linarith)]
    _ ≤ B' ^ D * (n : ℝ) ^ (δ + ε) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity)

theorem A0_poly {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ : ℕ} (hS : IsLocalData d S C₀ L₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ‖eulerCoeff (fun p => (S.A0 p)⁻¹) n‖ ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC⟩ := MainFinish.ramanujan_eulerCoeff (Qs := S.A0) (fun p hp => hS.constA p hp)
    (fun p hp => (hS.boundA 1 p hp).2.2.2.1) ε hε
  exact ⟨max C 1, by positivity, fun n _ =>
    (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

theorem b0_poly {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ : ℕ}
    (hS : IsLocalData d S C₀ L₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ‖eulerCoeff (fun p => S.A0 p) n‖ ≤ C * (n : ℝ) ^ (eta0 d + ε) := by
  refine euler_poly_bound (B := max 1 |C₀|) (K := |C₀|) (le_max_left _ _) (abs_nonneg _)
    (fun p hp l hl => ?_) hε
  have h := MainFinish.coeffBound_le (hS.boundA 1 p hp).1 hp.one_lt.le hl
  have e : ((p : ℝ) ^ l) ^ eta0 d = (p : ℝ) ^ (eta0 d * l) := by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _), mul_comm]
  rw [e]
  refine h.trans ?_
  gcongr
  exact le_max_right _ _

theorem family_poly {d : ℕ} (hd : 2 ≤ d) {n : ℕ} {S : Fin n → LocalData} {C₀ : ℝ} {L₀ : ℕ}
    (hS : ∀ i, IsLocalData d (S i) C₀ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ i m, 0 < m →
      ‖eulerCoeff (fun p => (S i).A0 p) m‖ ≤ C * (m : ℝ) ^ (3 * constructionEps d / 8) ∧
      ‖eulerCoeff (fun p => ((S i).A0 p)⁻¹) m‖ ≤ C * (m : ℝ) ^ (3 * constructionEps d / 8) := by
  have hτ : 0 < tau d := by
    have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
    unfold tau
    exact div_pos one_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
  have he : 0 < constructionEps d / 8 := by
    unfold constructionEps
    positivity
  choose CA hCA0 hCA using fun i => A0_poly (hS i) (ε := 3 * constructionEps d / 8) (by linarith)
  choose Cb hCb0 hCb using fun i => b0_poly (hS i) he
  have hexp : eta0 d + constructionEps d / 8 = 3 * constructionEps d / 8 := by
    unfold eta0 constructionEps
    ring
  have hle : ∀ j, CA j ≤ 1 + ∑ i, (CA i + Cb i) ∧ Cb j ≤ 1 + ∑ i, (CA i + Cb i) := by
    intro j
    have h := Finset.single_le_sum (f := fun i => CA i + Cb i)
      (fun i _ => (add_pos (hCA0 i) (hCb0 i)).le) (Finset.mem_univ j)
    constructor <;> linarith [hCA0 j, hCb0 j]
  have hpos : 0 < 1 + ∑ i, (CA i + Cb i) :=
    lt_of_lt_of_le one_pos (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      (add_pos (hCA0 i) (hCb0 i)).le))
  refine ⟨1 + ∑ i, (CA i + Cb i), hpos, fun i m hm => ⟨?_, ?_⟩⟩
  · have h := hCb i m hm
    rw [hexp] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hle i).2 (by positivity))
  · exact (hCA i m hm).trans (mul_le_mul_of_nonneg_right (hle i).1 (by positivity))

theorem initCoeff_bound {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ : ℕ} (hS : IsLocalData d S C₀ L₀)
    (ε : ℕ → ℤˣ) : ∃ CA : ℝ, ∀ m : ℕ, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m := by
  obtain ⟨C, hC⟩ := MainFinish.ramanujan_eulerCoeff (Qs := fun p => signed (ε p) (S.A0 p))
    (fun p hp => by rw [constantCoeff_signed, hS.constA p hp])
    (fun p hp => (hS.boundA (ε p) p hp).2.2.2.2) 1 one_pos
  refine ⟨C, fun m => ?_⟩
  have h := hC m
  rw [Real.rpow_one] at h
  exact h

end Selberg.FixedPoint
