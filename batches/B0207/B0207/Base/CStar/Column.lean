module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

namespace B0207

open scoped ComplexOrder
open ComplexConjugate

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {m : ℕ}

noncomputable def columnFunctional (h : Fin m → StrongDual ℂ A) (u : Fin m → A) :
    StrongDual ℂ A :=
  ∑ i, (h i).comp ((ContinuousLinearMap.mul ℂ A).flip (star (u i)))

omit [PartialOrder A] [StarOrderedRing A] in
theorem columnFunctional_apply (h : Fin m → StrongDual ℂ A) (u : Fin m → A) (x : A) :
    columnFunctional h u x = ∑ i, h i (x * star (u i)) := by
  simp [columnFunctional]

theorem mul_star_le_sum (b : Fin m → A) (i : Fin m) :
    b i * star (b i) ≤ ∑ j, b j * star (b j) :=
  Finset.single_le_sum (f := fun j => b j * star (b j))
    (fun j _ => mul_star_self_nonneg (b j)) (Finset.mem_univ i)

theorem sum_mul_star_nonneg (b : Fin m → A) : 0 ≤ ∑ j, b j * star (b j) :=
  Finset.sum_nonneg fun j _ => mul_star_self_nonneg (b j)

theorem norm_le_one_of_norm_sum_le_one {b : Fin m → A} (hb : ‖∑ i, b i * star (b i)‖ ≤ 1)
    (i : Fin m) : ‖b i‖ ≤ 1 := by
  have h2 : ‖b i * star (b i)‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg (mul_star_le_sum b i)
      (mul_star_self_nonneg _)).trans hb
  rw [CStarRing.norm_self_mul_star] at h2
  nlinarith [norm_nonneg (b i)]

theorem eq_zero_of_sum_mul_star_eq_zero {b : Fin m → A} (hb : ∑ i, b i * star (b i) = 0)
    (i : Fin m) : b i = 0 := by
  have h2 := CStarAlgebra.norm_le_norm_of_le_of_nonneg (mul_star_le_sum b i)
    (mul_star_self_nonneg _)
  rw [hb, norm_zero, CStarRing.norm_self_mul_star] at h2
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (b i)])

theorem mul_star_eq (c : ℂ) : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.mul_conj' c

omit [PartialOrder A] [StarOrderedRing A] in
theorem mul_add_smul_mul_star (x y : A) (μ : ℂ) : (x + μ • y) * star (x + μ • y) =
    x * star x + star μ • (x * star y) + μ • (y * star x) + (μ * star μ) • (y * star y) := by
  simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, mul_comm (star μ) μ]
  abel

omit [PartialOrder A] [StarOrderedRing A] in
theorem norm_one_le_one : ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · simp [Subsingleton.elim (1 : A) 0]
  · rw [norm_one]

omit [PartialOrder A] [StarOrderedRing A] in
theorem sum_smul_mul_star (c : ℂ) (b : Fin m → A) :
    ∑ i, (c • b i) * star (c • b i) = ((‖c‖ ^ 2 : ℝ) : ℂ) • ∑ i, b i * star (b i) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul, smul_mul_smul_comm, mul_star_eq c]

theorem norm_sum_le_mul_sqrt (h : Fin m → StrongDual ℂ A) {N : ℝ}
    (hN : ∀ b : Fin m → A, ‖∑ i, b i * star (b i)‖ ≤ 1 → ‖∑ i, h i (b i)‖ ≤ N)
    (b : Fin m → A) : ‖∑ i, h i (b i)‖ ≤ N * Real.sqrt ‖∑ i, b i * star (b i)‖ := by
  rcases (norm_nonneg (∑ i, b i * star (b i))).eq_or_lt with h0 | h0
  · have hz : ∀ i, b i = 0 :=
      eq_zero_of_sum_mul_star_eq_zero (norm_eq_zero.mp h0.symm)
    simp [hz]
  · set s := ‖∑ i, b i * star (b i)‖ with hs
    have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr h0
    set c : ℂ := (((Real.sqrt s)⁻¹ : ℝ) : ℂ) with hc
    have hcn : ‖c‖ = (Real.sqrt s)⁻¹ := by
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq)]
    have hrow : ‖∑ i, (c • b i) * star (c • b i)‖ ≤ 1 := by
      rw [sum_smul_mul_star, norm_smul, Complex.norm_real, Real.norm_eq_abs, hcn, ← hs, inv_pow,
        Real.sq_sqrt h0.le, abs_of_pos (inv_pos.mpr h0), inv_mul_cancel₀ h0.ne']
    have key := hN _ hrow
    simp only [map_smul, ← Finset.smul_sum, norm_smul, hcn] at key
    rw [inv_mul_le_iff₀ hsq] at key
    linarith

theorem column_attained (h : Fin m → StrongDual ℂ A) (u : Fin m → A) (N : ℝ)
    (hN : ∀ b : Fin m → A, ‖∑ i, h i (b i)‖ ≤ N * Real.sqrt ‖∑ i, b i * star (b i)‖)
    (hu : ∑ i, star (u i) * u i ≤ 1) (hhu : ∑ i, h i (star (u i)) = N) :
    Monotone (columnFunctional h u) ∧ ∀ i a, h i a = columnFunctional h u (a * u i) := by
  have hsu : 0 ≤ ∑ i, star (u i) * u i := Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
  have hN0 : 0 ≤ N := by
    have h1 : ‖∑ i, h i (star (u i))‖ ≤
        N * Real.sqrt ‖∑ i, star (u i) * star (star (u i))‖ := hN _
    rw [hhu, Complex.norm_real, Real.norm_eq_abs] at h1
    refine le_of_not_gt fun hneg => ?_
    have : N * Real.sqrt ‖∑ i, star (u i) * star (star (u i))‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.sqrt_nonneg _)
    have : |N| ≤ 0 := h1.trans this
    linarith [abs_pos.mpr hneg.ne]
  have hrowu : ∀ x : A, ∑ i, (x * star (u i)) * star (x * star (u i)) =
      x * (∑ i, star (u i) * u i) * star x := by
    intro x
    simp only [star_mul, star_star, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hbound : ∀ x : A, ‖columnFunctional h u x‖ ≤ N * ‖x‖ := by
    intro x
    rw [columnFunctional_apply]
    refine (hN _).trans (mul_le_mul_of_nonneg_left ?_ hN0)
    rw [hrowu]
    have h1 : x * (∑ i, star (u i) * u i) * star x ≤ x * 1 * star x :=
      star_right_conjugate_le_conjugate hu x
    have h2 := CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 (star_right_conjugate_nonneg hsu x)
    rw [mul_one, CStarRing.norm_self_mul_star] at h2
    calc Real.sqrt ‖x * (∑ i, star (u i) * u i) * star x‖ ≤ Real.sqrt (‖x‖ * ‖x‖) :=
          Real.sqrt_le_sqrt h2
      _ = ‖x‖ := Real.sqrt_mul_self (norm_nonneg x)
  have hone : columnFunctional h u 1 = N := by
    rw [columnFunctional_apply]
    simp only [one_mul]
    exact hhu
  have hopnorm : ‖columnFunctional h u‖ ≤ N :=
    ContinuousLinearMap.opNorm_le_bound _ hN0 hbound
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.monotone_iff_opNorm_eq_map_one, hone]
    rcases subsingleton_or_nontrivial A with hA | hA
    · have h0 : columnFunctional h u = 0 := by
        ext x
        simp [Subsingleton.elim x 0]
      have : N = 0 := by
        have h1 : (N : ℂ) = 0 := by
          rw [← hone, h0]
          rfl
        exact_mod_cast h1
      rw [h0, this, norm_zero]
    · have h1 : N ≤ ‖columnFunctional h u‖ := by
        have := (columnFunctional h u).le_opNorm 1
        rw [hone, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN0]
          at this
        exact this
      exact_mod_cast le_antisymm hopnorm h1
  · set v : A := CFC.sqrt (1 - ∑ i, star (u i) * u i) with hv
    have hv0 : 0 ≤ 1 - ∑ i, star (u i) * u i := sub_nonneg.mpr hu
    have hvv : v * v = 1 - ∑ i, star (u i) * u i := CFC.sqrt_mul_sqrt_self _ hv0
    have hvs : star v = v := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have hkernel : ∀ (b : Fin m → A) (c : A), ∑ i, b i * u i + c * v = 0 →
        ∑ i, h i (b i) = 0 := by
      intro b c hbc
      have hstar : ∑ i, star (u i) * star (b i) + v * star c = 0 := by
        have h1 := congrArg star hbc
        simpa [star_sum, star_mul, hvs] using h1
      set K := ∑ i, b i * star (b i) + c * star c with hK
      set x := ∑ i, h i (b i) with hx
      have hext : ∀ μ : ℂ, ‖(N : ℂ) + μ * x‖ ≤ N * Real.sqrt (1 + ‖μ‖ ^ 2 * ‖K‖) := by
        intro μ
        have e1 : ∑ i, h i (star (u i) + μ • b i) = (N : ℂ) + μ * x := by
          simp only [map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            hhu, ← hx]
        have e2 : ∑ i, (star (u i) + μ • b i) * star (star (u i) + μ • b i) +
            (v + μ • c) * star (v + μ • c) = 1 + ((‖μ‖ ^ 2 : ℝ) : ℂ) • K := by
          calc _ = (∑ i, star (u i) * u i + v * v) + μ • (∑ i, b i * u i + c * v) +
                star μ • (∑ i, star (u i) * star (b i) + v * star c) + (μ * star μ) • K := by
                simp only [mul_add_smul_mul_star, star_star, hvs, Finset.sum_add_distrib,
                  ← Finset.smul_sum, smul_add, hK]
                abel
            _ = 1 + ((‖μ‖ ^ 2 : ℝ) : ℂ) • K := by
                rw [hbc, hstar, hvv, smul_zero, smul_zero, add_zero, add_zero, add_sub_cancel,
                  mul_star_eq]
        calc ‖(N : ℂ) + μ * x‖ = ‖∑ i, h i (star (u i) + μ • b i)‖ := by rw [e1]
          _ ≤ N * Real.sqrt ‖∑ i, (star (u i) + μ • b i) * star (star (u i) + μ • b i)‖ :=
              hN _
          _ ≤ N * Real.sqrt ‖∑ i, (star (u i) + μ • b i) * star (star (u i) + μ • b i) +
                (v + μ • c) * star (v + μ • c)‖ :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
                (CStarAlgebra.norm_le_norm_of_le_of_nonneg
                  (le_add_of_nonneg_right (mul_star_self_nonneg _))
                  (sum_mul_star_nonneg (fun i => star (u i) + μ • b i)))) hN0
          _ = N * Real.sqrt ‖1 + ((‖μ‖ ^ 2 : ℝ) : ℂ) • K‖ := by rw [e2]
          _ ≤ N * Real.sqrt (1 + ‖μ‖ ^ 2 * ‖K‖) := by
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hN0
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by positivity)]
              linarith [norm_one_le_one (A := A)]
      set y := ‖x‖ ^ 2 with hy
      have hy0 : 0 ≤ y := by positivity
      have hk0 : 0 ≤ ‖K‖ := norm_nonneg _
      set ε : ℝ := 1 / (N * ‖K‖ + 1) with hε
      have hεpos : 0 < ε := by positivity
      have hεdef : ε * (N * ‖K‖ + 1) = 1 := by
        rw [hε]
        field_simp
      have h1 := hext ((ε : ℂ) * conj x)
      have hmx : (N : ℂ) + (ε : ℂ) * conj x * x = ((N + ε * y : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.conj_mul', hy]
        push_cast
        ring
      have hnm : ‖(ε : ℂ) * conj x‖ = ε * ‖x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεpos, Complex.norm_conj]
      rw [hmx, hnm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      have h2 : (N + ε * y) ^ 2 ≤ N ^ 2 * (1 + ε ^ 2 * y * ‖K‖) := by
        have h4 := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h4
        calc (N + ε * y) ^ 2 ≤ N ^ 2 * (1 + (ε * ‖x‖) ^ 2 * ‖K‖) := h4
          _ = N ^ 2 * (1 + ε ^ 2 * y * ‖K‖) := by rw [hy]; ring
      have h5 : ε * (2 * N * y + ε * y ^ 2) ≤ ε * (N ^ 2 * ε * y * ‖K‖) := by
        linear_combination h2
      have h6 : 2 * N * y + ε * y ^ 2 ≤ N ^ 2 * ε * y * ‖K‖ := le_of_mul_le_mul_left h5 hεpos
      have h7 : N ^ 2 * ε * y * ‖K‖ = N * y * (1 - ε) := by
        linear_combination (N * y) * hεdef
      have hNy : 0 ≤ N * y := mul_nonneg hN0 hy0
      have hNyε : 0 ≤ N * y * ε := mul_nonneg hNy hεpos.le
      have h8 : ε * y ^ 2 ≤ 0 := by linear_combination h6 + h7 + hNy + hNyε
      have h9 : y ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h8 hεpos) (sq_nonneg y)
      have h10 : y = 0 := (pow_eq_zero_iff two_ne_zero).mp h9
      exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (hy.symm.trans h10))
    intro i a
    have hsingle : ∑ j, (Pi.single i a : Fin m → A) j * u j = a * u i := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
        (by simp), Pi.single_eq_same]
    have hhsingle : ∑ j, h j ((Pi.single i a : Fin m → A) j) = h i a := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
        (by simp), Pi.single_eq_same]
    have hz := hkernel (fun j => (Pi.single i a : Fin m → A) j - a * u i * star (u j))
      (-(a * u i * v)) (by
      have e : ∑ j, ((Pi.single i a : Fin m → A) j - a * u i * star (u j)) * u j =
          a * u i - a * u i * ∑ j, star (u j) * u j := by
        simp only [sub_mul, Finset.sum_sub_distrib, hsingle, mul_assoc, Finset.mul_sum]
      rw [e, neg_mul, mul_assoc (a * u i) v v, hvv]
      noncomm_ring)
    simp only [map_sub, Finset.sum_sub_distrib, hhsingle, sub_eq_zero] at hz
    rw [hz, columnFunctional_apply]

end B0207
