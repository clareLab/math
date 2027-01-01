module

public import B0206.Interpolation.Couple.DualK
public import B0206.Interpolation.Couple.Equivalence

@[expose] public section

noncomputable section

namespace B0206.Interpolation

open Finset

theorem one_lt_conj {p : ℝ} (hp : 1 < p) : 1 < conj p := by
  unfold conj
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem one_div_add_one_div_conj {p : ℝ} (hp : 1 < p) : 1 / p + 1 / conj p = 1 := by
  unfold conj
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p ≠ 0 := by linarith
  field_simp
  ring

theorem conj_sub_one_mul {p : ℝ} (hp : 1 < p) : (conj p - 1) * p = conj p := by
  unfold conj
  have h1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

section Duality

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {A B : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem jFun_smul (hA : IsNormFun A) (hB : IsNormFun B) (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (f : E) :
    jFun A B t (c • f) = c * jFun A B t f := by
  unfold jFun
  rw [hA.smul, hB.smul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]
  congr 1
  ring

theorem apply_le_jFun_dual (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 < t)
    (μ : Module.Dual ℝ E) (g : E) :
    μ g ≤ t⁻¹ * kFun (dualOf B) (dualOf A) t μ * jFun A B t g := by
  have hJ0 : 0 ≤ jFun A B t g := le_max_of_le_left (hA.nonneg g)
  rcases hJ0.lt_or_eq with hJ | hJ
  · set c := t / jFun A B t g
    have hc : 0 < c := div_pos ht hJ
    have hBf : B (c • g) ≤ 1 := by
      rw [hB.smul, abs_of_pos hc]
      have : t * B g ≤ jFun A B t g := le_max_right _ _
      calc c * B g = (t * B g) / jFun A B t g := by simp only [c]; ring
        _ ≤ 1 := by rw [div_le_one hJ]; exact this
    have hAf : A (c • g) ≤ t := by
      rw [hA.smul, abs_of_pos hc]
      have : A g ≤ jFun A B t g := le_max_left _ _
      calc c * A g = t * (A g / jFun A B t g) := by simp only [c]; ring
        _ ≤ t * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ ht.le
            rw [div_le_one hJ]
            exact this
        _ = t := mul_one t
    have h := apply_le_kFun_dual hB hA μ hBf hAf
    rw [map_smul, smul_eq_mul] at h
    calc μ g = c⁻¹ * (c * μ g) := by field_simp
      _ ≤ c⁻¹ * kFun (dualOf B) (dualOf A) t μ := mul_le_mul_of_nonneg_left h (inv_pos.2 hc).le
      _ = t⁻¹ * kFun (dualOf B) (dualOf A) t μ * jFun A B t g := by
          simp only [c]
          field_simp
  · have hAg : A g = 0 := le_antisymm (hJ ▸ le_max_left _ _) (hA.nonneg g)
    have hg : g = 0 := hA.eq_zero g hAg
    subst hg
    rw [← hJ, mul_zero, map_zero]

theorem exists_jFun_dual_eq (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 < t)
    (μ : Module.Dual ℝ E) :
    ∃ g, jFun A B t g ≤ 1 ∧ μ g = t⁻¹ * kFun (dualOf B) (dualOf A) t μ := by
  obtain ⟨f, hBf, hAf, hf⟩ := exists_kFun_dual_eq hB hA ht μ
  refine ⟨t⁻¹ • f, max_le ?_ ?_, by rw [map_smul, smul_eq_mul, hf]⟩
  · rw [hA.smul, abs_of_pos (inv_pos.2 ht)]
    calc t⁻¹ * A f ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hAf (inv_pos.2 ht).le
      _ = 1 := inv_mul_cancel₀ ht.ne'
  · rw [hB.smul, abs_of_pos (inv_pos.2 ht), ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    exact hBf

theorem two_rpow_inv_eq (p : ℝ) (hp : 1 < p) (j : ℤ) :
    ((2 : ℝ) ^ (j : ℝ))⁻¹ =
      (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / conj p)) * (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) := by
  rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add two_pos]
  congr 1
  have h := one_div_add_one_div_conj hp
  linear_combination (-(j : ℝ)) * h

theorem dualOf_kNorm_le (hA : IsNormFun A) (hB : IsNormFun B) {p : ℝ} (hp : 1 < p)
    (μ : Module.Dual ℝ E) :
    dualOf (kNorm A B p) μ ≤ 3 * kNorm (dualOf B) (dualOf A) (conj p) μ := by
  have hA' := isNormFun_dualOf hA
  have hB' := isNormFun_dualOf hB
  have hq := one_lt_conj hp
  have hq0 : 0 < conj p := zero_lt_one.trans hq
  have hW := isNormFun_kNorm hA hB hp
  have hqp : Real.HolderConjugate (conj p) p := (Real.HolderConjugate.conjExponent hp).symm
  set c : ℤ → ℝ := fun j => kTerm (dualOf B) (dualOf A) (conj p) j μ
  have hc : ∀ j, 0 ≤ c j := fun j => kTerm_nonneg hB' hA' _ j μ
  set N := kNorm (dualOf B) (dualOf A) (conj p) μ
  have hN0 : 0 ≤ N := (isNormFun_kNorm hB' hA' hq).nonneg μ
  refine dualOf_le hW fun f hf => ?_
  obtain ⟨s, g, rfl, hs⟩ := exists_jSum_le hA hB hp f
  set a : ℤ → ℝ := fun j =>
    (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * jFun A B ((2 : ℝ) ^ (j : ℝ)) (g j)
  have ha : ∀ j, 0 ≤ a j := fun j => mul_nonneg (two_rpow_nonneg _)
    (le_max_of_le_left (hA.nonneg _))
  have h1 : μ (∑ j ∈ s, g j) ≤ ∑ j ∈ s, c j * a j := by
    rw [map_sum]
    refine sum_le_sum fun j _ => ?_
    refine (apply_le_jFun_dual hA hB (two_rpow_pos (j : ℝ)) μ (g j)).trans (le_of_eq ?_)
    simp only [c, a, kTerm]
    rw [two_rpow_inv_eq p hp j]
    ring
  have h2 : ∑ j ∈ s, c j * a j ≤
      (∑ j ∈ s, c j ^ conj p) ^ (1 / conj p) * (∑ j ∈ s, a j ^ p) ^ (1 / p) :=
    Real.inner_le_Lp_mul_Lq_of_nonneg s hqp (fun j _ => hc j) (fun j _ => ha j)
  have h3 : (∑ j ∈ s, c j ^ conj p) ^ (1 / conj p) ≤ N := by
    simp only [N]
    rw [kNorm_eq]
    refine Real.rpow_le_rpow (sum_nonneg fun j _ => Real.rpow_nonneg (hc j) _) ?_
      (one_div_nonneg.2 hq0.le)
    exact (kTerm_summable hB' hA' hq μ).sum_le_tsum _ fun j _ => Real.rpow_nonneg (hc j) _
  have h4 : (∑ j ∈ s, a j ^ p) ^ (1 / p) ≤ 3 := by
    have : jSum A B p s g = (∑ j ∈ s, a j ^ p) ^ (1 / p) := rfl
    rw [← this]
    linarith
  have h5 : 0 ≤ (∑ j ∈ s, a j ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (ha j) _) _
  calc μ (∑ j ∈ s, g j) ≤ (∑ j ∈ s, c j ^ conj p) ^ (1 / conj p) * (∑ j ∈ s, a j ^ p) ^ (1 / p) :=
        h1.trans h2
    _ ≤ N * 3 := mul_le_mul h3 h4 h5 hN0
    _ = 3 * N := mul_comm _ _

theorem kNorm_dual_le (hA : IsNormFun A) (hB : IsNormFun B) {p : ℝ} (hp : 1 < p)
    (μ : Module.Dual ℝ E) :
    kNorm (dualOf B) (dualOf A) (conj p) μ ≤ kappa p * dualOf (kNorm A B p) μ := by
  have hA' := isNormFun_dualOf hA
  have hB' := isNormFun_dualOf hB
  have hq := one_lt_conj hp
  have hq0 : 0 < conj p := zero_lt_one.trans hq
  have hp0 : 0 < p := by linarith
  have hW := isNormFun_kNorm hA hB hp
  set W' := dualOf (kNorm A B p) μ
  have hW'0 : 0 ≤ W' := dualOf_nonneg hW μ
  have hk := kappa_pos hp
  set c : ℤ → ℝ := fun j => kTerm (dualOf B) (dualOf A) (conj p) j μ
  have hc : ∀ j, 0 ≤ c j := fun j => kTerm_nonneg hB' hA' _ j μ
  have hsum := one_div_add_one_div_conj hp
  have hpart : ∀ F : Finset ℤ, ∑ j ∈ F, c j ^ conj p ≤ (kappa p * W') ^ conj p := by
    intro F
    set S := ∑ j ∈ F, c j ^ conj p
    have hS0 : 0 ≤ S := sum_nonneg fun j _ => Real.rpow_nonneg (hc j) _
    have hg : ∀ j : ℤ, ∃ g, jFun A B ((2 : ℝ) ^ (j : ℝ)) g ≤ 1 ∧
        μ g = ((2 : ℝ) ^ (j : ℝ))⁻¹ * kFun (dualOf B) (dualOf A) ((2 : ℝ) ^ (j : ℝ)) μ :=
      fun j => exists_jFun_dual_eq hA hB (two_rpow_pos _) μ
    choose g hgJ hgμ using hg
    set lam : ℤ → ℝ := fun j => (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / p)) * c j ^ (conj p - 1)
    have hlam : ∀ j, 0 ≤ lam j := fun j =>
      mul_nonneg (two_rpow_nonneg _) (Real.rpow_nonneg (hc j) _)
    set f : ℤ → E := fun j => lam j • g j
    have hterm : ∀ j : ℤ, (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * jFun A B ((2 : ℝ) ^ (j : ℝ)) (f j) ≤
        c j ^ (conj p - 1) := by
      intro j
      simp only [f]
      rw [jFun_smul hA hB _ (hlam j)]
      calc (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * (lam j * jFun A B ((2 : ℝ) ^ (j : ℝ)) (g j))
          ≤ (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * (lam j * 1) := by
            gcongr
            · exact hlam j
            · exact hgJ j
        _ = c j ^ (conj p - 1) := by
            simp only [lam]
            rw [mul_one, ← mul_assoc, ← Real.rpow_add two_pos,
              show -(j : ℝ) * (1 - 1 / p) + (j : ℝ) * (1 - 1 / p) = 0 by ring, Real.rpow_zero,
              one_mul]
    have hjSum : jSum A B p F f ≤ S ^ (1 / p) := by
      unfold jSum
      refine Real.rpow_le_rpow (sum_nonneg fun j _ => Real.rpow_nonneg (mul_nonneg
        (two_rpow_nonneg _) (le_max_of_le_left (hA.nonneg _))) _) ?_ (by positivity)
      refine sum_le_sum fun j _ => ?_
      calc ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * jFun A B ((2 : ℝ) ^ (j : ℝ)) (f j)) ^ p
          ≤ (c j ^ (conj p - 1)) ^ p :=
            Real.rpow_le_rpow (mul_nonneg (two_rpow_nonneg _)
              (le_max_of_le_left (hA.nonneg _))) (hterm j) hp0.le
        _ = c j ^ conj p := by
            rw [← Real.rpow_mul (hc j), conj_sub_one_mul hp]
    have hWf : kNorm A B p (∑ j ∈ F, f j) ≤ kappa p * S ^ (1 / p) :=
      (kNorm_sum_le hA hB hp F f).trans (mul_le_mul_of_nonneg_left hjSum hk.le)
    have hμf : μ (∑ j ∈ F, f j) = S := by
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [f, map_smul, smul_eq_mul]
      rw [hgμ j]
      simp only [lam, c, kTerm]
      have e1 : (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / p)) * ((2 : ℝ) ^ (j : ℝ))⁻¹ =
          (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / conj p)) := by
        rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add two_pos]
        congr 1
        linear_combination (-(j : ℝ)) * hsum
      have hcj := hc j
      simp only [c, kTerm] at hcj
      set K := kFun (dualOf B) (dualOf A) ((2 : ℝ) ^ (j : ℝ)) μ
      set x := (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / conj p)) * K
      calc (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / p)) * x ^ (conj p - 1) * (((2 : ℝ) ^ (j : ℝ))⁻¹ * K)
          = x ^ (conj p - 1) * (((2 : ℝ) ^ ((j : ℝ) * (1 - 1 / p)) *
            ((2 : ℝ) ^ (j : ℝ))⁻¹) * K) := by ring
        _ = x ^ (conj p - 1) * x := by rw [e1]
        _ = x ^ conj p := by
            rw [← Real.rpow_add_one' hcj (by linarith : (0 : ℝ) < conj p - 1 + 1).ne',
              sub_add_cancel]
    have hle : S ≤ W' * (kappa p * S ^ (1 / p)) := by
      calc S = μ (∑ j ∈ F, f j) := hμf.symm
        _ ≤ W' * kNorm A B p (∑ j ∈ F, f j) := apply_le_dualOf_mul hW μ _
        _ ≤ W' * (kappa p * S ^ (1 / p)) := mul_le_mul_of_nonneg_left hWf hW'0
    rcases hS0.lt_or_eq with hSpos | hS
    · have hsplit : S = S ^ (1 / p) * S ^ (1 / conj p) := by
        rw [← Real.rpow_add hSpos, hsum, Real.rpow_one]
      have hSp : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hSpos _
      have h1 : S ^ (1 / conj p) ≤ kappa p * W' := by
        have : S ^ (1 / p) * S ^ (1 / conj p) ≤ S ^ (1 / p) * (kappa p * W') := by
          rw [← hsplit]
          linarith [hle]
        exact le_of_mul_le_mul_left this hSp
      calc S = (S ^ (1 / conj p)) ^ conj p := by
            rw [← Real.rpow_mul hS0, one_div_mul_cancel hq0.ne', Real.rpow_one]
        _ ≤ (kappa p * W') ^ conj p :=
            Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) h1 hq0.le
    · rw [← hS]
      exact Real.rpow_nonneg (mul_nonneg hk.le hW'0) _
  have htsum : ∑' j, c j ^ conj p ≤ (kappa p * W') ^ conj p :=
    Real.tsum_le_of_sum_le (fun j => Real.rpow_nonneg (hc j) _) hpart
  rw [kNorm_eq]
  calc (∑' j : ℤ, kTerm (dualOf B) (dualOf A) (conj p) j μ ^ conj p) ^ (1 / conj p)
      ≤ ((kappa p * W') ^ conj p) ^ (1 / conj p) :=
        Real.rpow_le_rpow (tsum_nonneg fun j => Real.rpow_nonneg (hc j) _) htsum
          (by positivity)
    _ = kappa p * W' := by
        rw [← Real.rpow_mul (mul_nonneg hk.le hW'0), mul_one_div_cancel hq0.ne', Real.rpow_one]

theorem couple_duality (hA : IsNormFun A) (hB : IsNormFun B) {p : ℝ} (hp : 1 < p)
    (μ : Module.Dual ℝ E) :
    (kappa p)⁻¹ * kNorm (dualOf B) (dualOf A) (conj p) μ ≤ dualOf (kNorm A B p) μ ∧
      dualOf (kNorm A B p) μ ≤ 3 * kNorm (dualOf B) (dualOf A) (conj p) μ := by
  refine ⟨?_, dualOf_kNorm_le hA hB hp μ⟩
  have hk := kappa_pos hp
  have h := kNorm_dual_le hA hB hp μ
  calc (kappa p)⁻¹ * kNorm (dualOf B) (dualOf A) (conj p) μ
      ≤ (kappa p)⁻¹ * (kappa p * dualOf (kNorm A B p) μ) :=
        mul_le_mul_of_nonneg_left h (inv_pos.2 hk).le
    _ = dualOf (kNorm A B p) μ := by field_simp

end Duality

end B0206.Interpolation
