module

public import B0198.Arithmetic.NegativeReciprocals
public import B0198.Arithmetic.NegativeProjection

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic NumberField Finset Filter
open scoped Classical Topology

section Field

variable {K : Type} [Field K] [NumberField K]

theorem log_eulerRatio_le_general (χ : RayCharacter K) (p : PrimeIdeal K) :
    Real.log (eulerRatio χ p) ≤
      2 * (if χ.value p.asIdeal ≠ 1 then (primeNorm p)⁻¹ else 0) + 4 * (primeNorm p ^ 2)⁻¹ := by
  have hp := primeNorm_two_le p
  have hp' := primeNorm_pos p
  have hp1 : 0 < primeNorm p - 1 := by linarith
  have he : 1 / (primeNorm p - 1) ≤ (primeNorm p)⁻¹ + 2 * (primeNorm p ^ 2)⁻¹ := by
    field_simp
    linarith
  have hd : 0 ≤ (primeNorm p ^ 2)⁻¹ := by positivity
  refine (Real.log_le_sub_one_of_pos (eulerRatio_pos χ p)).trans ?_
  by_cases h : χ.value p.asIdeal = 1
  · have e1 : eulerRatio χ p = 1 := by simp [eulerRatio, h]
    have e2 : (if χ.value p.asIdeal ≠ 1 then (primeNorm p)⁻¹ else 0) = 0 := by simp [h]
    rw [e1, e2]
    linarith
  · have hn := χ.norm_le_one (integralPrime p)
    change ‖χ.value p.asIdeal‖ ≤ 1 at hn
    have e1 : eulerRatio χ p = (primeNorm p + ‖χ.value p.asIdeal‖) / (primeNorm p - 1) := by
      simp [eulerRatio, h]
    have e2 : (if χ.value p.asIdeal ≠ 1 then (primeNorm p)⁻¹ else 0) = (primeNorm p)⁻¹ := by
      simp [h]
    rw [e1, e2]
    have e3 : (primeNorm p + ‖χ.value p.asIdeal‖) / (primeNorm p - 1) - 1 =
        (‖χ.value p.asIdeal‖ + 1) / (primeNorm p - 1) := by
      field_simp
      ring
    have e4 : (‖χ.value p.asIdeal‖ + 1) / (primeNorm p - 1) ≤ 2 * (1 / (primeNorm p - 1)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hp1.le
    linarith

theorem log_eulerProduct_le_general (χ : RayCharacter K) (Y : ℝ) :
    Real.log (∏ p ∈ primesUpTo K Y, eulerRatio χ p) ≤
      2 * reciprocalSum (fun p : PrimeIdeal K => χ.value p.asIdeal ≠ 1) Y +
      4 * ∑' I : IntegralIdeal K, (idealNorm I ^ 2)⁻¹ := by
  let s := primesUpTo K Y
  have hh := (summable_reciprocal_square K).sum_le_tsum (s.image integralPrime)
    (fun _ _ => by positivity)
  rw [sum_image integralPrime_injective.injOn] at hh
  rw [Real.log_prod (fun p _ => (eulerRatio_pos χ p).ne')]
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)))
  simp only [reciprocalSum, sum_filter, mul_sum, ← sum_add_distrib, s]
  exact sum_le_sum fun p _ => log_eulerRatio_le_general χ p

theorem negativeReciprocals_general (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ Y : ℝ, 3 ≤ Y →
      Real.log (Real.log Y) - C * (1 + Real.log (1 + Real.log (2 * idealNorm χ.modulus))) ≤
        2 * reciprocalSum (fun p : PrimeIdeal K => χ.value p.asIdeal ≠ 1) Y := by
  obtain ⟨a, ha, hl⟩ := harmonicSum_lower K
  obtain ⟨b, hb, hu⟩ := harmonicSum_ray K
  let D := ∑' I : IntegralIdeal K, (idealNorm I ^ 2)⁻¹
  let C₀ := |Real.log a| + |Real.log b| + 4 * |D| + 1
  refine ⟨C₀ + 1, by positivity, fun χ hχ Y hy => ?_⟩
  let M := idealNorm χ.modulus
  let B := b * (1 + Real.log M)
  have hm := Real.log_nonneg (one_le_idealNorm χ.modulus)
  have hm' : 0 < 1 + Real.log M := add_pos_of_pos_of_nonneg one_pos hm
  have hy1 : 1 < Y := by linarith
  have hp := Real.log_pos hy1
  have hs : ∀ X : ℝ, 0 ≤ X → X ≤ Y →
      ‖harmonicSum (primePart χ (primesUpTo K Y)) X‖ ≤ B := by
    intro X hx hxy
    refine le_trans (le_of_eq (congrArg norm ?_)) (hu χ hχ X)
    apply sum_congr rfl
    intro I hi
    rw [primePart_eq χ (((mem_idealsUpTo hx I).mp hi).trans hxy)]
  have he := (hl _ hy1.le).trans (harmonicSum_euler_bound χ _ (mul_pos hb hm') hs Y
    (zero_le_one.trans hy1.le) le_rfl)
  have hh := Real.log_le_log (mul_pos ha hp) he
  have ht := prod_pos (s := primesUpTo K Y) (fun p _ => eulerRatio_pos χ p)
  rw [Real.log_mul ha.ne' hp.ne', Real.log_mul (mul_pos hb hm').ne' ht.ne',
    Real.log_mul hb.ne' hm'.ne'] at hh
  have hv := log_eulerProduct_le_general χ Y
  have hu2 := log_modulus_mono (one_le_idealNorm χ.modulus) (show (1 : ℝ) ≤ 2 by norm_num)
  have hp2 : 0 ≤ Real.log (1 + Real.log (idealNorm χ.modulus)) :=
    Real.log_nonneg (le_add_of_nonneg_right hm)
  have hC₀ : 0 ≤ C₀ := by positivity
  have hsharp : Real.log (Real.log Y) - C₀ - Real.log (1 + Real.log M) ≤
      2 * reciprocalSum (fun p : PrimeIdeal K => χ.value p.asIdeal ≠ 1) Y := by
    unfold M at hh
    linarith only [hh, hv, neg_abs_le (Real.log a), le_abs_self (Real.log b), le_abs_self D]
  linarith only [hsharp, hu2, mul_nonneg hC₀ (hp2.trans hu2)]

end Field

section Projection

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def detectsP (χ : RayCharacter K) (p : PrimeIdeal F) : Prop :=
  splitsCompletely K p ∧ ∃ q : PrimeIdeal K, q.asIdeal ∈ p.asIdeal.primesOver (𝓞 K) ∧
    χ.value q.asIdeal ≠ 1

variable [FiniteDimensional F K] [IsGalois F K]

theorem projection_general :
    ∃ B : ℝ, 0 < B ∧ ∀ (χ : RayCharacter K) (Y : ℝ), 0 ≤ Y →
      reciprocalSum (fun q : PrimeIdeal K => χ.value q.asIdeal ≠ 1) Y ≤
        Module.finrank F K * reciprocalSum (detectsP F K χ) Y + B := by
  obtain ⟨B, hb, hB⟩ := nonsplit_prime_sum_bound F K
  refine ⟨B, hb, fun χ Y hy => ?_⟩
  let s := (primesUpTo K Y).filter fun q => χ.value q.asIdeal ≠ 1
  let g (p : PrimeIdeal F) := ∑ q ∈ s with primeBelow F q = p, (primeNorm q)⁻¹
  have hh (p : PrimeIdeal F) : g p ≤ primeFiberSum K p Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      fun q _ _ => (inv_pos.mpr (primeNorm_pos q)).le
  have he : reciprocalSum (fun q : PrimeIdeal K => χ.value q.asIdeal ≠ 1) Y =
      ∑ p ∈ primesUpTo F Y, g p := by
    rw [reciprocalSum]
    convert (sum_fiberwise_of_maps_to (s := s) (t := primesUpTo F Y) (g := primeBelow F)
      (fun q h => (mem_primesUpTo hy _).mpr ((primeNorm_below q).trans
        ((mem_primesUpTo hy q).mp (mem_filter.mp h).1))) (fun q => (primeNorm q)⁻¹)).symm
  rw [he]
  refine le_trans ?_ (add_le_add le_rfl (hB Y hy))
  rw [reciprocalSum, sum_filter, mul_sum, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases hs : splitsCompletely K p
  · rw [ite_eq_right (not_not.mpr hs), add_zero]
    split_ifs with h
    · exact (hh p).trans_eq (primeFiberSum_split K hy hp hs)
    · rw [mul_zero]
      exact le_of_eq (sum_eq_zero fun q hq => False.elim
        (h ⟨hs, q, (primeBelow_eq_iff p q).mp (mem_filter.mp hq).2,
          (mem_filter.mp (mem_filter.mp hq).1).2⟩))
  · rw [ite_eq_left hs, ite_eq_right (show ¬ detectsP F K χ p from fun h => hs h.1),
      mul_zero, zero_add]
    exact hh p

theorem jointReciprocals_general (D : ℝ) (hd : 0 < D) :
    ∀ᶠ b : ℝ in atTop, ∀ χ : RayCharacter K, χ.Nonprincipal →
      Real.log (idealNorm χ.modulus) ≤ D * b ^ 9 →
      b / (8 * Module.finrank F K) ≤
        reciprocalSum (detectsP F K χ) (Real.exp (Real.exp (b / 2))) -
          reciprocalSum (detectsP F K χ) (Real.exp (b ^ 8)) := by
  obtain ⟨C, hc, hχ⟩ := negativeReciprocals_general K
  obtain ⟨A, _, ha⟩ := projection_general F K
  obtain ⟨E, _, he⟩ := mertens_exp_pow F 8 (by decide)
  let d : ℝ := Module.finrank F K
  have hn : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have ht : Tendsto (fun b : ℝ => Real.exp (Real.exp (b / 2))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  have hl := affine_log_le_quarter (C * (1 + Real.log (2 + D)) + 2 * A + 2 * d * E)
    (9 * C + 16 * d)
  filter_upwards [he, hl, ht.eventually (eventually_ge_atTop 3), eventually_ge_atTop 1]
    with b he hl hy hp
  intro χ hne hmod
  let Y := Real.exp (Real.exp (b / 2))
  let Z := Real.exp (b ^ 8)
  let P := detectsP F K χ
  have hY : Real.log (Real.log Y) = b / 2 := by simp [Y]
  have h1 := hχ χ hne Y hy
  rw [hY] at h1
  have h2 := mul_le_mul_of_nonneg_left (modulus_log_bound χ.modulus hd hp hmod) hc.le
  have h3 := ha χ Y (Real.exp_pos _).le
  norm_num at he
  have h5 := mul_le_mul_of_nonneg_left ((reciprocalSum_le P Z).trans he) hn.le
  change b / (8 * d) ≤ reciprocalSum P Y - reciprocalSum P Z
  rw [div_le_iff₀ (by positivity)]
  change _ ≤ d * reciprocalSum P Y + A at h3
  linarith only [h1, h2, h3, h5, hl]

end Projection

end B0199.Moment.Arith
