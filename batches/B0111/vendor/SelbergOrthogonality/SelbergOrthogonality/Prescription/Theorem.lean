module

public import SelbergOrthogonality.Prescription.Data
public import SelbergOrthogonality.Prescription.PrimeSum

@[expose] public section

noncomputable section

open Finset Polynomial Filter
open scoped ComplexConjugate PowerSeries

namespace Selberg.Prescription

theorem eulerCoeff_congr {P P' : ℕ → ℂ⟦X⟧} (h : ∀ p, p.Prime → P p = P' p) :
    eulerCoeff P = eulerCoeff P' := by
  ext n
  show (if n = 0 then 0 else n.factorization.prod fun q k => PowerSeries.coeff k (P q)) =
    (if n = 0 then 0 else n.factorization.prod fun q k => PowerSeries.coeff k (P' q))
  split_ifs with hn
  · rfl
  · apply Finsupp.prod_congr
    intro p hp
    rw [Nat.support_factorization] at hp
    rw [h p (Nat.prime_of_mem_primeFactors hp)]

theorem eulerCoeff_prime {P : ℕ → ℂ⟦X⟧} {p : ℕ} (hp : p.Prime)
    (h0 : PowerSeries.coeff 0 (P p) = 1) : eulerCoeff P p = PowerSeries.coeff 1 (P p) := by
  show (if p = 0 then 0 else p.factorization.prod fun q k => PowerSeries.coeff k (P q)) = _
  rw [ite_eq_right hp.ne_zero, hp.factorization, Finsupp.prod_single_index h0]

theorem coe_prod_linear {d : ℕ} (α : Fin d → ℂ) :
    ((∏ j, (1 - C (α j) * X) : ℂ[X]) : ℂ⟦X⟧) =
      ∏ j, (1 - PowerSeries.C (α j) * PowerSeries.X) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp

theorem unitEuler_of_factors {d : ℕ} {U : ℕ → ℂ[X]}
    (h : ∀ p, p.Prime → ∃ α : Fin d → ℂ, Function.Injective α ∧ (∀ j, ‖α j‖ = 1) ∧
      U p = ∏ j, (1 - C (α j) * X)) :
    ∃ α, UnitEuler d (eulerCoeff fun p => ((U p : ℂ⟦X⟧))⁻¹) α := by
  classical
  let α : ℕ → Fin d → ℂ := fun p =>
    if hp : p.Prime then Classical.choose (h p hp) else fun _ => 0
  refine ⟨α, fun p hp => ?_, ?_⟩
  · have := Classical.choose_spec (h p hp)
    simp only [α, dite_eq_left hp]
    exact ⟨this.2.1, this.1⟩
  · apply eulerCoeff_congr
    intro p hp
    have hs := Classical.choose_spec (h p hp)
    simp only [α, dite_eq_left hp, unitFactor]
    generalize Classical.choose (h p hp) = β at hs ⊢
    rw [hs.2.2, coe_prod_linear]

theorem coeff_inv_unit {P : ℂ[X]} (hP : UnitPoly P) :
    PowerSeries.coeff 0 ((P : ℂ⟦X⟧)⁻¹) = 1 ∧ PowerSeries.coeff 1 ((P : ℂ⟦X⟧)⁻¹) = -P.coeff 1 := by
  have hc := constantCoeff_coe_unit hP
  constructor
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hc, inv_one]
  · have h := coeff_one_mul_inv (f := 1) (by simp) hc
    rw [one_mul] at h
    rw [h, Polynomial.coeff_coe, PowerSeries.coeff_one]
    simp

theorem small_le_inv_log {d p : ℕ} (hd : 2 ≤ d) (hp : 3 ≤ p) {x : ℝ}
    (hx : x ≤ (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ)) : x ≤ 1 / Real.log p := by
  have hlog := one_lt_log hp
  have hl0 : 0 ≤ Real.log p := by linarith
  have hθ : 0 ≤ thetaMain d := by
    unfold thetaMain
    have h1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : 0 ≤ (d : ℝ) - 1 := by linarith
    apply div_nonneg zero_le_one
    exact mul_nonneg (by positivity) h2
  have h1 : (p : ℝ) ^ (-thetaMain d) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ p)) (by linarith)
  have h2 : Real.log p ^ (-3 : ℝ) ≤ 1 / Real.log p := by
    rw [Real.rpow_neg hl0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
    apply inv_anti₀ (by linarith)
    have := mul_pos (mul_pos (by linarith : 0 < Real.log p) (by linarith : 0 < Real.log p - 1))
      (by linarith : 0 < Real.log p + 1)
    nlinarith
  have h3 : 0 ≤ Real.log p ^ (-3 : ℝ) := Real.rpow_nonneg hl0 _
  calc x ≤ (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ) := hx
    _ ≤ 1 * (1 / Real.log p) := mul_le_mul h1 h2 h3 zero_le_one
    _ = 1 / Real.log p := one_mul _

theorem pair_error_bound {d : ℝ} (hd : 0 ≤ d) {A B c c' e : ℂ} {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hA : ‖A‖ ≤ d) (hB : ‖B‖ ≤ d) (hc : ‖c‖ ≤ u) (hc' : ‖c'‖ ≤ u)
    (he : e = 1 ∨ e = -1) :
    ‖(e * (A * ((1 - u : ℝ) : ℂ)) + c) * conj (e * (B * ((1 - u : ℝ) : ℂ)) + c') -
        A * conj B‖ ≤ (2 * d ^ 2 + 2 * d + 1) * u := by
  have hce : conj e = e := by rcases he with rfl | rfl <;> simp
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hconj : conj (e * (B * ((1 - u : ℝ) : ℂ)) + c') =
      e * (conj B * ((1 - u : ℝ) : ℂ)) + conj c' := by
    rw [map_add, map_mul, map_mul, hce, Complex.conj_ofReal]
  rw [hconj]
  have hid : (e * (A * ((1 - u : ℝ) : ℂ)) + c) * (e * (conj B * ((1 - u : ℝ) : ℂ)) + conj c') -
      A * conj B = A * conj B * (((((1 - u) ^ 2 - 1 : ℝ)) : ℂ)) +
        e * ((1 - u : ℝ) : ℂ) * (A * conj c' + c * conj B) + c * conj c' := by
    push_cast
    linear_combination (A * conj B * (1 - (u : ℂ)) ^ 2) * he2
  rw [hid]
  have hA0 := norm_nonneg A
  have hB0 := norm_nonneg B
  have hc0 := norm_nonneg c
  have hc0' := norm_nonneg c'
  have h1 : ‖A * conj B * (((((1 - u) ^ 2 - 1 : ℝ)) : ℂ))‖ ≤ d * d * (2 * u) := by
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hr : |(1 - u) ^ 2 - 1| ≤ 2 * u := by
      rw [abs_le]; constructor <;> nlinarith
    exact mul_le_mul (mul_le_mul hA hB hB0 hd) hr (abs_nonneg _) (by positivity)
  have h2 : ‖e * ((1 - u : ℝ) : ℂ) * (A * conj c' + c * conj B)‖ ≤ 1 * 1 * (d * u + u * d) := by
    rw [norm_mul, norm_mul, norm_of_sign he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - u)]
    have h3 : ‖A * conj c' + c * conj B‖ ≤ d * u + u * d := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      exact add_le_add (mul_le_mul hA hc' hc0' hd) (mul_le_mul hc hB hB0 hu0)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) zero_le_one) h3 (norm_nonneg _)
      (by norm_num)
  have h4 : ‖c * conj c'‖ ≤ u * u := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hc hc' hc0' hu0
  have h5 : u * u ≤ u := by nlinarith
  calc _ ≤ ‖A * conj B * (((((1 - u) ^ 2 - 1 : ℝ)) : ℂ))‖ +
        ‖e * ((1 - u : ℝ) : ℂ) * (A * conj c' + c * conj B)‖ + ‖c * conj c'‖ :=
        norm_add₃_le
    _ ≤ d * d * (2 * u) + 1 * 1 * (d * u + u * d) + u * u := by gcongr
    _ ≤ (2 * d ^ 2 + 2 * d + 1) * u := by nlinarith

def presWeight (N : ℕ) (i : Fin N) : ℂ := (((i : ℕ) + 1 : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)

theorem presWeight_norm {N : ℕ} (i : Fin N) : ‖presWeight N i‖ < 1 := by
  unfold presWeight
  rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_lt_one (by positivity)]
  exact_mod_cast (by omega : (i : ℕ) + 1 < N + 1)

theorem presWeight_im {N : ℕ} (i : Fin N) : (presWeight N i).im = 0 := by
  unfold presWeight
  rw [Complex.div_natCast_im]
  simp

theorem presWeight_injective {N : ℕ} : Function.Injective (presWeight N) := by
  intro i j h
  unfold presWeight at h
  have hN : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
  rw [div_left_inj' hN] at h
  have h' : (i : ℕ) + 1 = (j : ℕ) + 1 := by exact_mod_cast h
  exact Fin.ext (by omega)

theorem baseArch_degree (d L : ℕ) : (baseArch d L).degree = d := by
  change 2 * (∑ j : Fin (d % 2 + d / 2),
    Fin.append (fun _ : Fin (d % 2) => (1 / 2 : ℝ)) (fun _ : Fin (d / 2) => (1 : ℝ)) j) = d
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hd : ((d % 2 : ℕ) : ℝ) + 2 * ((d / 2 : ℕ) : ℝ) = (d : ℝ) := by
    exact_mod_cast (show d % 2 + 2 * (d / 2) = d by omega)
  linarith

theorem sameEntireFE_of_base {d L N : ℕ} {F : Fin N → Coeff}
    (h : ∀ i, BaseConclusion d L (F i)) : SameEntireFE d F :=
  ⟨baseArch d L, baseArch_degree d L, fun i => (h i).2.2.1⟩

theorem pointData_coeff {d : ℕ} (hd : 3 ≤ d) {z : ℕ → ℂ} (hz : PointsOK d z) {L : ℕ}
    (hL : 81 ≤ L) (ε : ℕ → ℤˣ) (c : ℕ → ℂ)
    (hadm : ∀ p, p.Prime → L ≤ p → Admissible p (c p)) :
    (∃ α, UnitEuler d (localCoeff (pointData d z) L ε c) α) ∧
      ∀ p, p.Prime → localCoeff (pointData d z) L ε c p =
        ((ε p : ℤ) : ℂ) * z p + if p < L then 0 else c p := by
  let e : ℕ → ℂ := fun p => ((ε p : ℤ) : ℂ)
  have he : ∀ p, e p = 1 ∨ e p = -1 := fun p => unit_cast (ε p)
  have hen : ∀ p, ‖e p‖ = 1 := fun p => norm_of_sign (he p)
  let c' : ℕ → ℂ := fun p => if p < L then 0 else c p
  let U : ℕ → ℂ[X] := fun p => localPoly d (z p) (e p) (e p * z p + c' p)
  have hfits : ∀ p, p.Prime → Fits d (z p) (e p * z p + c' p) := by
    intro p hp
    by_cases hpL : p < L
    · simpa [c', hpL] using point_fits hz hp (hen p)
    · have hLp : L ≤ p := not_lt.mp hpL
      simpa [c', hpL] using point_fits_adm hz hp (hL.trans hLp) (hen p) (hadm p hp hLp)
  have hF : localCoeff (pointData d z) L ε c = eulerCoeff fun p => ((U p : ℂ⟦X⟧))⁻¹ := by
    apply eulerCoeff_congr
    intro p hp
    by_cases hpL : p < L
    · simp only [ite_eq_left hpL, U, c', add_zero]
      congr 1
      simp only [pointData, signed]
      rw [rescale_coe, localPoly_sign (by omega) _ (unit_cast (ε p))]
    · simp only [ite_eq_right hpL, U, c', pointData]
      rfl
  refine ⟨?_, fun p hp => ?_⟩
  · rw [hF]
    exact unitEuler_of_factors fun p hp => localPoly_factor hd (he p) (hfits p hp)
  · obtain ⟨hU, -, hU1⟩ := localPoly_data hd (he p) (hfits p hp)
    obtain ⟨h0, h1⟩ := coeff_inv_unit hU
    rw [hF, eulerCoeff_prime hp h0, h1, hU1, neg_neg]

theorem prescription_core {extra : Coeff → Prop} (hmain : MainTheorem extra) {d N : ℕ}
    (hd : 5 ≤ d) (t : Fin N → ℕ → ℂ) (ht : ∀ j p, p.Prime → ‖t j p‖ ≤ d) :
    ∃ F, PrescriptionFamily d N t F ∧ (∀ j, (∀ p, p.Prime → (t j p).im = 0) → RealCoeff (F j)) ∧
      ∀ j, extra (F j) := by
  have hd3 : 3 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let z : Fin N → ℕ → ℂ := fun i => presPoint (t i) (presWeight N i)
  have hz : ∀ i, PointsOK d (z i) := fun i => presPoint_ok hd2 (ht i) (presWeight_norm i)
  let S : Fin N → LocalData := fun i => pointData d (z i)
  obtain ⟨L₁, hL₁⟩ := hmain d hd N S (presC d) 81 (fun i => pointData_isLocal hd (hz i))
  let L := max L₁ 81
  have hL81 : 81 ≤ L := le_max_right _ _
  obtain ⟨ε, c, hc⟩ := hL₁ L (le_max_left _ _)
  let F : Fin N → Coeff := fun i => localCoeff (S i) L ε (c i)
  let e : ℕ → ℂ := fun p => ((ε p : ℤ) : ℂ)
  have he : ∀ p, e p = 1 ∨ e p = -1 := fun p => unit_cast (ε p)
  have hen : ∀ p, ‖e p‖ = 1 := fun p => norm_of_sign (he p)
  have hadm : ∀ i p, p.Prime → L ≤ p → Admissible p (c i p) := by
    intro i p hp hLp
    exact small_le_inv_log hd2 (by omega) ((hc i).1 p hp hLp)
  have hpt := fun i => pointData_coeff hd3 (hz i) hL81 ε (c i) (hadm i)
  have hcoef : ∀ i p, p.Prime → F i p = e p * z i p + if p < L then 0 else c i p :=
    fun i => (hpt i).2
  refine ⟨F, ⟨?_, fun i => (hc i).2.1.1, sameEntireFE_of_base (fun i => (hc i).2.1),
    fun i => (hpt i).1, ?_⟩, ?_, fun i => (hc i).2.2.2⟩
  · intro i j hij
    have h2 : F i 2 = F j 2 := by rw [hij]
    rw [hcoef i 2 Nat.prime_two, hcoef j 2 Nat.prime_two, ite_eq_left (show 2 < L by omega),
      ite_eq_left (show 2 < L by omega), add_zero, add_zero] at h2
    have hne : e 2 ≠ 0 := by intro h0; have := hen 2; rw [h0, norm_zero] at this; norm_num at this
    have h3 := mul_left_cancel₀ hne h2
    simp only [z, presPoint] at h3
    exact presWeight_injective h3
  · intro i j
    have hK : (0 : ℝ) ≤ 2 * (d : ℝ) ^ 2 + 2 * d + 1 := by positivity
    refine Summable.of_norm_bounded_eventually
      ((summable_primes_inv_mul_log).mul_left (2 * (d : ℝ) ^ 2 + 2 * d + 1)) ?_
    rw [Filter.eventually_cofinite]
    refine ((Set.finite_lt_nat L).preimage Subtype.val_injective.injOn).subset ?_
    intro p hp
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hp ⊢
    by_contra hpL
    apply hp
    have hLp : L ≤ (p : ℕ) := not_lt.mp hpL
    have hp3 : 3 ≤ (p : ℕ) := by omega
    have hlog := one_lt_log hp3
    have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
    have hu0 : 0 ≤ 1 / Real.log p := by positivity
    have hu1 : 1 / Real.log p ≤ 1 := by rw [div_le_one (by linarith)]; exact hlog.le
    have hci := hadm i p p.prop hLp
    have hcj := hadm j p p.prop hLp
    rw [hcoef i p p.prop, hcoef j p p.prop]
    simp only [z, presPoint, ite_eq_right (show ¬ (p : ℕ) < L from hpL),
      ite_eq_right (show (p : ℕ) ≠ 2 by omega)]
    have hb := pair_error_bound (Nat.cast_nonneg d) hu0 hu1 (ht i p p.prop) (ht j p p.prop)
      hci hcj (he p)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖(e p * (t i p * ((1 - 1 / Real.log p : ℝ) : ℂ)) + c i p) *
          conj (e p * (t j p * ((1 - 1 / Real.log p : ℝ) : ℂ)) + c j p) -
          t i p * conj (t j p)‖ / p ≤
        ((2 * (d : ℝ) ^ 2 + 2 * d + 1) * (1 / Real.log p)) / p :=
          div_le_div_of_nonneg_right hb hp0.le
      _ = (2 * (d : ℝ) ^ 2 + 2 * d + 1) * (1 / ((p : ℝ) * Real.log p)) := by
          field_simp
  · intro i hreal
    exact (hc i).2.2.1 (pointData_real hd (hz i) (fun p hp =>
      conj_presPoint (t := t i) (p := p) (hreal p hp) (presWeight_im i)))

theorem prescription_of_main (hmain : MainTheorem fun _ => True) : PrescriptionTheorem := by
  intro d N hd _ t ht
  obtain ⟨F, hF, hreal, -⟩ := prescription_core hmain hd t ht
  exact ⟨⟨F, hF⟩, fun h => ⟨F, hF, fun j => hreal j (h j)⟩⟩

end Selberg.Prescription
