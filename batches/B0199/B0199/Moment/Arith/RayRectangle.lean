module

public import B0198.Arithmetic.UniformRaySums
public import B0198.Arithmetic.ModulusCancellation
public import B0198.Arithmetic.NegativeReciprocals
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic
open scoped ComplexConjugate ContDiff

variable {K : Type} [Field K] [NumberField K]

def conjRayCharacter (χ : RayCharacter K) : RayCharacter K where
  modulus := χ.modulus
  value := (starRingEnd ℂ).toMonoidWithZeroHom.comp χ.value
  norm_eq := by
    intro I h
    change ‖conj (χ.value I.val)‖ = 1
    rw [RCLike.norm_conj, χ.norm_eq I h]
  vanishes := by
    intro I h
    change conj (χ.value I.val) = 0
    rw [χ.vanishes I h, map_zero]
  principal := by
    intro x hx hm hs
    change conj (χ.value (Ideal.span {x})) = 1
    rw [χ.principal x hx hm hs, map_one]

theorem product_conj_value (χ ψ : RayCharacter K) (I : IntegralIdeal K) :
    (χ.product (conjRayCharacter ψ)).value I.val = χ.value I.val * conj (ψ.value I.val) :=
  rfl

theorem product_conj_nonprincipal {χ ψ : RayCharacter K} (h : χ.Distinct ψ) :
    (χ.product (conjRayCharacter ψ)).Nonprincipal := by
  obtain ⟨I, hi, hj, he⟩ := h
  refine ⟨I, hi.mul_right hj, fun hprod => he ?_⟩
  rw [product_conj_value] at hprod
  have hn : conj (ψ.value I.val) * ψ.value I.val = 1 := by
    rw [RCLike.conj_mul, ψ.norm_eq I hj]
    simp
  calc χ.value I.val = χ.value I.val * (conj (ψ.value I.val) * ψ.value I.val) := by
        rw [hn, mul_one]
    _ = ψ.value I.val := by rw [← mul_assoc, hprod, one_mul]

theorem rectangle_correlation_general (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K ≤ n → ∀ (B : ℝ), 1 ≤ B → ∀ χ ψ : RayCharacter K,
      χ.Distinct ψ →
      ‖∑ I ∈ idealsUpTo K (3 * B), (intervalWeight (idealNorm I / B) : ℂ) *
        (χ.value I.val * conj (ψ.value I.val))‖ ≤
          C * rayBound n (χ.product (conjRayCharacter ψ)) * Real.sqrt B := by
  have hw : ContDiff ℝ ∞ (fun x => (intervalWeight x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp intervalWeight.contDiff
  obtain ⟨C, hc, he⟩ := smoothRaySum n _ hw intervalWeight_support.2 intervalWeight_support.1
  refine ⟨C, hc, fun K _ _ hn B hb χ ψ hd => ?_⟩
  have hp := one_pos.trans_le hb
  refine le_trans (le_of_eq (congrArg norm ?_))
    (he K hn (χ.product (conjRayCharacter ψ)) (product_conj_nonprincipal hd) B hb)
  symm
  simp_rw [product_conj_value]
  apply finsum_eq_sum_of_support_subset
  intro I hi
  rw [Finset.mem_coe, mem_idealsUpTo (by positivity)]
  by_contra! hlt
  exact hi (by simp [intervalWeight_zero ((lt_div_iff₀ hp).mpr hlt)])

theorem rayRectangle (n : ℕ) (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ n →
    ∀ (A B C₀ : ℝ), 1 ≤ A → 1 ≤ B → 0 ≤ C₀ →
    ∀ (r : ℕ) (s : Finset (IntegralIdeal K)) (χ : Fin r → RayCharacter K)
      (u : Fin r → ℂ) (v : IntegralIdeal K → ℂ),
    r ≤ c * A → s.card ≤ c * B →
    (∀ I ∈ s, idealNorm I ∈ Set.Icc B (2 * B)) →
    (∀ i, idealNorm (χ i).modulus ≤ A ^ C₀) →
    (∀ i j, i ≠ j → (χ i).Distinct (χ j)) →
    (∀ i, ‖u i‖ ≤ 1) → (∀ I ∈ s, ‖v I‖ ≤ 1) →
    ‖∑ i, ∑ I ∈ s, u i * v I * (χ i).value I.val‖ ≤
      C * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
        (absoluteDiscriminant K * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) /
          B ^ (1 / 4 : ℝ)) := by
  obtain ⟨D, hd, hD⟩ := idealCount_diagonal n
  obtain ⟨P, hp, hP⟩ := rectangle_correlation_general n
  let J := P * 2 ^ (10 * (n + 1))
  have hj : 0 < J := by unfold J; positivity
  refine ⟨1 + c ^ 2 * D + c ^ 3 * J, by positivity, ?_⟩
  intro K _ _ hn A B C₀ ha hb hC r s χ u v hr hs hi hχ hne hu hv
  have ha' := one_pos.trans_le ha
  have hb' := one_pos.trans_le hb
  let M := (absoluteDiscriminant K * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀))
  let L := (1 + Real.log B) ^ n
  let W (I : IntegralIdeal K) := intervalWeight (idealNorm I / B)
  let f (i : Fin r) (I : IntegralIdeal K) := (χ i).value I.val
  let t := idealsUpTo K (3 * B)
  have hl : 0 ≤ L := pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hb)) _
  have hm : 0 ≤ M := Real.rpow_nonneg
    (mul_nonneg (zero_le_one.trans (one_le_absoluteDiscriminant K)) ha'.le) _
  have hw (I) : W I ∈ Set.Icc (0 : ℝ) 1 := ⟨intervalWeight.nonneg, intervalWeight.le_one⟩
  have ht : s ⊆ t := fun I hI => (mem_idealsUpTo (by positivity) I).mpr (by
    linarith [(hi I hI).2])
  have he (I) (hI : I ∈ s) : W I = 1 :=
    intervalWeight_one ⟨(one_le_div hb').mpr (hi I hI).1, (div_le_iff₀ hb').mpr (hi I hI).2⟩
  have ho (i j) (hij : i ≠ j) :
      ‖∑ I ∈ t, (W I : ℂ) * (f i I * conj (f j I))‖ ≤ J * M ^ 2 * Real.sqrt B := by
    refine (hP K hn B hb _ _ (hne i j hij)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    unfold J M
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (rayBound_product n ha hC (ψ := conjRayCharacter (χ j)) (hχ i) (hχ j)) hp.le
  have hh := weighted_rectangle ht f u v W hu hv hw he (fun i => (χ i).norm_le_one)
    (by positivity) ho
  apply rectangle_sqrt ha' hb' hc hd hj hl hm
  refine hh.trans (mul_le_mul hs ?_ (by positivity) (by positivity))
  exact add_le_add (mul_le_mul hr (hD K hn B hb) (Nat.cast_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr _) (by positivity))

end B0199.Moment.Arith
