module

public import B0206.Banach.Permanence
public import B0206.Banach.Khintchine
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Lp.PiLp

@[expose] public section

namespace B0206.Banach

open Finset Filter Topology

noncomputable section

theorem sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s f g)

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem rademacherMean_nonneg {n : ℕ} (x : Fin n → X) : 0 ≤ rademacherMean x :=
  Real.sqrt_nonneg _

theorem rademacherMean_sq {n : ℕ} (x : Fin n → X) :
    rademacherMean x ^ 2 = (∑ ε : Fin n → Bool, ‖∑ i, sgn (ε i) • x i‖ ^ 2) / 2 ^ n :=
  Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun ε _ => sq_nonneg _) (by positivity))

theorem rademacherMean_single (v : X) : rademacherMean (fun _ : Fin 1 => v) = ‖v‖ := by
  have h : ∀ ε : Fin 1 → Bool, ‖∑ i : Fin 1, sgn (ε i) • v‖ ^ 2 = ‖v‖ ^ 2 := fun ε => by
    rw [Fin.sum_univ_one, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq (sgn (ε 0)),
      sgn_mul_self, one_mul]
  rw [rademacherMean, Finset.sum_congr rfl fun ε _ => h ε, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_signs 1, pow_one, mul_div_cancel_left₀ _ two_ne_zero,
    Real.sqrt_sq (norm_nonneg v)]

theorem rademacherMean_zero {n : ℕ} : rademacherMean (0 : Fin n → X) = 0 := by
  simp [rademacherMean]

theorem eq_zero_of_typeConst_neg {a T : ℝ} (ha : 0 < a) (hT : T < 0) (h : TypeConst X a T)
    (v : X) : v = 0 := by
  have h1 := h 1 (fun _ => v)
  rw [rademacherMean_single, Fin.sum_univ_one, ← Real.rpow_mul (norm_nonneg v),
    mul_one_div_cancel ha.ne', Real.rpow_one] at h1
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])

theorem eq_zero_of_cotypeConst_neg {b C : ℝ} (hb : 0 < b) (hC : C < 0) (h : CotypeConst X b C)
    (v : X) : v = 0 := by
  have h1 := h 1 (fun _ => v)
  rw [rademacherMean_single, Fin.sum_univ_one, ← Real.rpow_mul (norm_nonneg v),
    mul_one_div_cancel hb.ne', Real.rpow_one] at h1
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])

theorem eq_zero_of_orthoBound_neg {N : ℕ} (hN : 0 < N) {K : ℝ} (hK : K < 0)
    (h : OrthoBound X N K) (v : X) : v = 0 := by
  have h1 := h 1 (one_mem _) (fun _ => v)
  simp only [sum_one_smul] at h1
  have hX : 0 ≤ (∑ _i : Fin N, ‖v‖ ^ 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
  have hX0 : (∑ _i : Fin N, ‖v‖ ^ 2) ^ (1 / 2 : ℝ) = 0 := le_antisymm (by nlinarith) hX
  rw [Real.rpow_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hX0
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 := (mul_eq_zero.1 hX0).resolve_left hn'
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

end Normed

section EllTwo

variable {J : Type*} {E : J → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]

omit [∀ j, NormedSpace ℝ (E j)] in
theorem lp_norm_sq (f : lp E 2) : ‖f‖ ^ 2 = ∑' j, ‖f j‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  rw [show (2 : ENNReal).toReal = 2 by norm_num] at h
  simpa only [Real.rpow_two] using h

omit [∀ j, NormedSpace ℝ (E j)] in
theorem lp_summable_sq (f : lp E 2) : Summable fun j => ‖f j‖ ^ 2 := by
  have h := Memℓp.summable (p := 2) (by norm_num) (lp.memℓp f)
  rw [show (2 : ENNReal).toReal = 2 by norm_num] at h
  simpa only [Real.rpow_two] using h

omit [∀ j, NormedSpace ℝ (E j)] in
theorem lp_sum_sq_le (f : lp E 2) (s : Finset J) : ∑ j ∈ s, ‖f j‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [lp_norm_sq]
  exact (lp_summable_sq f).sum_le_tsum s fun j _ => sq_nonneg _

theorem lp_coe_sum_smul {n : ℕ} (a : Fin n → ℝ) (x : Fin n → lp E 2) (j : J) :
    (∑ i, a i • x i : lp E 2) j = ∑ i, a i • x i j := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply]

omit [∀ j, NormedSpace ℝ (E j)] in
theorem lp_eq_zero_of_forall (hz : ∀ j (v : E j), v = 0) (f : lp E 2) : f = 0 :=
  lp.ext (by
    funext j
    rw [lp.coeFn_zero]
    exact hz j _)

omit [∀ j, NormedSpace ℝ (E j)] in
theorem norm_single_sub [DecidableEq J] (j : J) (x y : E j) :
    ‖lp.single 2 j x - lp.single 2 j y‖ = ‖x - y‖ := by
  rw [← lp.single_sub, lp.norm_single (by norm_num)]

theorem orthoBound_lp {N : ℕ} {K : ℝ} (h : ∀ j, OrthoBound (E j) N K) :
    OrthoBound (lp E 2) N K := by
  intro U hU x
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  rcases lt_or_ge K 0 with hK | hK
  · have hx : x = 0 := funext fun i =>
      lp_eq_zero_of_forall (fun j v => eq_zero_of_orthoBound_neg hN hK (h j) v) _
    subst hx
    simp
  have hsq : ∀ j, ∑ i, ‖∑ k, U i k • x k j‖ ^ 2 ≤ K ^ 2 * ∑ k, ‖x k j‖ ^ 2 := fun j => by
    have h1 := h j U hU (fun k => x k j)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h1
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h2
  have hs1 : ∀ i, Summable fun j => ‖∑ k, U i k • x k j‖ ^ 2 := fun i => by
    have := lp_summable_sq (∑ k, U i k • x k)
    simpa only [lp_coe_sum_smul] using this
  have hL : ∑ i, ‖∑ k, U i k • x k‖ ^ 2 = ∑' j, ∑ i, ‖∑ k, U i k • x k j‖ ^ 2 := by
    rw [Summable.tsum_finsetSum fun i _ => hs1 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lp_norm_sq]
    simp only [lp_coe_sum_smul]
  have hR : ∑ k, ‖x k‖ ^ 2 = ∑' j, ∑ k, ‖x k j‖ ^ 2 := by
    rw [Summable.tsum_finsetSum fun k _ => lp_summable_sq (x k)]
    exact Finset.sum_congr rfl fun k _ => lp_norm_sq (x k)
  have hle : ∑ i, ‖∑ k, U i k • x k‖ ^ 2 ≤ K ^ 2 * ∑ k, ‖x k‖ ^ 2 := by
    rw [hL, hR, ← tsum_mul_left]
    exact (summable_sum fun i _ => hs1 i).tsum_le_tsum hsq
      ((summable_sum fun k _ => lp_summable_sq (x k)).mul_left _)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  calc Real.sqrt (∑ i, ‖∑ k, U i k • x k‖ ^ 2) ≤ Real.sqrt (K ^ 2 * ∑ k, ‖x k‖ ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = K * Real.sqrt (∑ k, ‖x k‖ ^ 2) := by rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]

theorem rademacherMean_sq_lp {n : ℕ} (x : Fin n → lp E 2) :
    rademacherMean x ^ 2 = ∑' j, rademacherMean (fun i => x i j) ^ 2 := by
  have hsum : ∀ ε : Fin n → Bool, Summable fun j => ‖∑ i, sgn (ε i) • x i j‖ ^ 2 := fun ε => by
    have := lp_summable_sq (∑ i, sgn (ε i) • x i)
    simpa only [lp_coe_sum_smul] using this
  simp only [rademacherMean_sq]
  rw [tsum_div_const, Summable.tsum_finsetSum fun ε _ => hsum ε]
  congr 1
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [lp_norm_sq]
  simp only [lp_coe_sum_smul]

theorem summable_rademacherMean_sq {n : ℕ} (x : Fin n → lp E 2) :
    Summable fun j => rademacherMean (fun i => x i j) ^ 2 := by
  have hsum : ∀ ε : Fin n → Bool, Summable fun j => ‖∑ i, sgn (ε i) • x i j‖ ^ 2 := fun ε => by
    have := lp_summable_sq (∑ i, sgn (ε i) • x i)
    simpa only [lp_coe_sum_smul] using this
  simp only [rademacherMean_sq]
  exact (summable_sum fun ε _ => hsum ε).div_const _

theorem typeConst_lp {a T : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (h : ∀ j, TypeConst (E j) a T) :
    TypeConst (lp E 2) a T := by
  intro n x
  have ha0 : 0 < a := by linarith
  rcases lt_or_ge T 0 with hT | hT
  · have hx : x = 0 := funext fun i =>
      lp_eq_zero_of_forall (fun j v => eq_zero_of_typeConst_neg ha0 hT (h j) v) _
    subst hx
    rw [rademacherMean_zero]
    simp only [Pi.zero_apply, norm_zero, Real.zero_rpow ha0.ne', Finset.sum_const_zero,
      Real.zero_rpow (one_div_pos.2 ha0).ne', mul_zero, le_refl]
  set S : J → ℝ := fun j => ∑ i, ‖x i j‖ ^ a with hSdef
  have hS0 : ∀ j, 0 ≤ S j := fun j => Finset.sum_nonneg fun i _ => Real.rpow_nonneg
    (norm_nonneg _) _
  have hSpow : ∀ j, (S j ^ (1 / a)) ^ 2 = S j ^ (2 / a) := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hS0 j)]
    congr 1
    push_cast
    ring
  have hβ : ∀ j, rademacherMean (fun i => x i j) ^ 2 ≤ T ^ 2 * S j ^ (2 / a) := fun j => by
    have h1 := h j n (fun i => x i j)
    have h2 := pow_le_pow_left₀ (rademacherMean_nonneg _) h1 2
    rwa [mul_pow, hSpow] at h2
  have hq1 : 1 ≤ 2 / a := by rw [le_div_iff₀ ha0]; linarith
  have hfact : Fact (1 ≤ ENNReal.ofReal (2 / a)) := ⟨by rw [ENNReal.one_le_ofReal]; exact hq1⟩
  have hq : (ENNReal.ofReal (2 / a)).toReal = 2 / a := ENNReal.toReal_ofReal (by positivity)
  have hq0 : 0 < (ENNReal.ofReal (2 / a)).toReal := by rw [hq]; positivity
  have hmink : ∀ t : Finset J, ∑ j ∈ t, S j ^ (2 / a) ≤ (∑ i, ‖x i‖ ^ a) ^ (2 / a) := by
    intro t
    let g : Fin n → PiLp (ENNReal.ofReal (2 / a)) (fun _ : t => ℝ) :=
      fun i => WithLp.toLp (ENNReal.ofReal (2 / a)) (fun j => ‖x i j‖ ^ a)
    have hg : ∀ i, ‖g i‖ ≤ ‖x i‖ ^ a := fun i => by
      rw [PiLp.norm_eq_sum hq0, hq]
      have e1 : ∀ j : t, ‖(g i) j‖ ^ (2 / a) = ‖x i j‖ ^ 2 := fun j => by
        show ‖‖x i j‖ ^ a‖ ^ (2 / a) = ‖x i j‖ ^ 2
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), show a * (2 / a) = 2 by field_simp, Real.rpow_two]
      rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_coe_sort t
        (fun j => ‖x i j‖ ^ 2)]
      calc (∑ j ∈ t, ‖x i j‖ ^ 2) ^ (1 / (2 / a)) ≤ (‖x i‖ ^ 2) ^ (1 / (2 / a)) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => sq_nonneg _) (lp_sum_sq_le (x i) t)
              (by positivity)
        _ = ‖x i‖ ^ a := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
            congr 1
            push_cast
            field_simp
    have hsum : ‖∑ i, g i‖ = (∑ j ∈ t, S j ^ (2 / a)) ^ (a / 2) := by
      rw [PiLp.norm_eq_sum hq0, hq]
      have e2 : ∀ j : t, ‖(∑ i, g i) j‖ ^ (2 / a) = S j ^ (2 / a) := fun j => by
        have hc : (∑ i, g i) j = S j := by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
        rw [hc, Real.norm_of_nonneg (hS0 j)]
      rw [Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_coe_sort t (fun j => S j ^ (2 / a))]
      congr 1
      field_simp
    have h3 : (∑ j ∈ t, S j ^ (2 / a)) ^ (a / 2) ≤ ∑ i, ‖x i‖ ^ a := by
      rw [← hsum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hg i)
    have hT0 : 0 ≤ ∑ j ∈ t, S j ^ (2 / a) :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hS0 j) _
    calc ∑ j ∈ t, S j ^ (2 / a) = ((∑ j ∈ t, S j ^ (2 / a)) ^ (a / 2)) ^ (2 / a) := by
          rw [← Real.rpow_mul hT0, show a / 2 * (2 / a) = 1 by field_simp, Real.rpow_one]
      _ ≤ (∑ i, ‖x i‖ ^ a) ^ (2 / a) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hT0 _) h3 (by positivity)
  have hsummS : Summable fun j => S j ^ (2 / a) :=
    summable_of_sum_le (fun j => Real.rpow_nonneg (hS0 j) _) hmink
  have htsum : ∑' j, S j ^ (2 / a) ≤ (∑ i, ‖x i‖ ^ a) ^ (2 / a) :=
    Real.tsum_le_of_sum_le (fun j => Real.rpow_nonneg (hS0 j) _) hmink
  have hrm : rademacherMean x ^ 2 ≤ (T * (∑ i, ‖x i‖ ^ a) ^ (1 / a)) ^ 2 := by
    rw [rademacherMean_sq_lp, mul_pow]
    have hR0 : 0 ≤ ∑ i, ‖x i‖ ^ a := Finset.sum_nonneg fun i _ => Real.rpow_nonneg
      (norm_nonneg _) _
    rw [← Real.rpow_natCast ((∑ i, ‖x i‖ ^ a) ^ (1 / a)) 2, ← Real.rpow_mul hR0,
      show 1 / a * ((2 : ℕ) : ℝ) = 2 / a by push_cast; ring]
    calc ∑' j, rademacherMean (fun i => x i j) ^ 2 ≤ ∑' j, T ^ 2 * S j ^ (2 / a) :=
          (summable_rademacherMean_sq x).tsum_le_tsum hβ (hsummS.mul_left _)
      _ = T ^ 2 * ∑' j, S j ^ (2 / a) := tsum_mul_left
      _ ≤ T ^ 2 * (∑ i, ‖x i‖ ^ a) ^ (2 / a) := mul_le_mul_of_nonneg_left htsum (sq_nonneg T)
  exact (pow_le_pow_iff_left₀ (rademacherMean_nonneg _) (mul_nonneg hT (Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) _)) two_ne_zero).1 hrm

theorem cotypeConst_lp {b C : ℝ} (hb : 2 ≤ b) (h : ∀ j, CotypeConst (E j) b C) :
    CotypeConst (lp E 2) b C := by
  intro n x
  have hb0 : 0 < b := by linarith
  rcases lt_or_ge C 0 with hC | hC
  · have hx : x = 0 := funext fun i =>
      lp_eq_zero_of_forall (fun j v => eq_zero_of_cotypeConst_neg hb0 hC (h j) v) _
    subst hx
    rw [rademacherMean_zero]
    simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hb0.ne', Finset.sum_const_zero,
      Real.zero_rpow (one_div_pos.2 hb0).ne', mul_zero, le_refl]
  set γ : J → ℝ := fun j => (∑ i, ‖x i j‖ ^ b) ^ (1 / b) with hγdef
  have hγ : ∀ j, γ j ^ 2 ≤ C ^ 2 * rademacherMean (fun i => x i j) ^ 2 := fun j => by
    have h1 := h j n (fun i => x i j)
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (norm_nonneg _) _) _) h1 2
    rwa [mul_pow] at h2
  have hsumm := summable_rademacherMean_sq x
  have hγs : Summable fun j => γ j ^ 2 :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) hγ (hsumm.mul_left _)
  have hr1 : 1 ≤ b / 2 := by linarith
  have hfact : Fact (1 ≤ ENNReal.ofReal (b / 2)) := ⟨by rw [ENNReal.one_le_ofReal]; exact hr1⟩
  have hr : (ENNReal.ofReal (b / 2)).toReal = b / 2 := ENNReal.toReal_ofReal (by positivity)
  have hr0 : 0 < (ENNReal.ofReal (b / 2)).toReal := by rw [hr]; positivity
  have hmink : ∀ t : Finset J,
      (∑ i, (∑ j ∈ t, ‖x i j‖ ^ 2) ^ (b / 2)) ^ (2 / b) ≤ ∑ j ∈ t, γ j ^ 2 := by
    intro t
    let hv : J → PiLp (ENNReal.ofReal (b / 2)) (fun _ : Fin n => ℝ) :=
      fun j => WithLp.toLp (ENNReal.ofReal (b / 2)) (fun i => ‖x i j‖ ^ 2)
    have hnorm : ∀ j, ‖hv j‖ = γ j ^ 2 := fun j => by
      rw [PiLp.norm_eq_sum hr0, hr]
      have e1 : ∀ i, ‖(hv j) i‖ ^ (b / 2) = ‖x i j‖ ^ b := fun i => by
        show ‖‖x i j‖ ^ 2‖ ^ (b / 2) = ‖x i j‖ ^ b
        rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
          show (2 : ℝ) * (b / 2) = b by ring]
      rw [Finset.sum_congr rfl fun i _ => e1 i]
      simp only [γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg
        (norm_nonneg _) _)]
      congr 1
      push_cast
      field_simp
    have hsum : ‖∑ j ∈ t, hv j‖ = (∑ i, (∑ j ∈ t, ‖x i j‖ ^ 2) ^ (b / 2)) ^ (2 / b) := by
      rw [PiLp.norm_eq_sum hr0, hr]
      have e2 : ∀ i, ‖(∑ j ∈ t, hv j) i‖ ^ (b / 2) = (∑ j ∈ t, ‖x i j‖ ^ 2) ^ (b / 2) :=
        fun i => by
          have hc : (∑ j ∈ t, hv j) i = ∑ j ∈ t, ‖x i j‖ ^ 2 := by
            rw [WithLp.ofLp_sum, Finset.sum_apply]
          rw [hc, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      rw [Finset.sum_congr rfl fun i _ => e2 i]
      congr 1
      field_simp
    rw [← hsum]
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_congr rfl fun j _ => hnorm j).le
  have hlim : Tendsto (fun t : Finset J => (∑ i, (∑ j ∈ t, ‖x i j‖ ^ 2) ^ (b / 2)) ^ (2 / b))
      atTop (𝓝 ((∑ i, (‖x i‖ ^ 2) ^ (b / 2)) ^ (2 / b))) := by
    have hi : ∀ i, Tendsto (fun t : Finset J => ∑ j ∈ t, ‖x i j‖ ^ 2) atTop
        (𝓝 (‖x i‖ ^ 2)) := fun i => by
      rw [lp_norm_sq]
      exact (lp_summable_sq (x i)).hasSum
    exact (tendsto_finsetSum _ fun i _ => (hi i).rpow_const (Or.inr (by positivity))).rpow_const
      (Or.inr (by positivity))
  have hbound : (∑ i, (‖x i‖ ^ 2) ^ (b / 2)) ^ (2 / b) ≤ C ^ 2 * rademacherMean x ^ 2 := by
    rw [rademacherMean_sq_lp, ← tsum_mul_left]
    refine le_of_tendsto' hlim fun t => (hmink t).trans ?_
    exact (hγs.sum_le_tsum t fun j _ => sq_nonneg _).trans
      (hγs.tsum_le_tsum hγ (hsumm.mul_left _))
  have hR0 : 0 ≤ ∑ i, ‖x i‖ ^ b := Finset.sum_nonneg fun i _ => Real.rpow_nonneg
    (norm_nonneg _) _
  have e : (∑ i, (‖x i‖ ^ 2) ^ (b / 2)) ^ (2 / b) = ((∑ i, ‖x i‖ ^ b) ^ (1 / b)) ^ 2 := by
    have e1 : ∀ i, (‖x i‖ ^ 2) ^ (b / 2) = ‖x i‖ ^ b := fun i => by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (b / 2) = b by ring]
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hR0]
    congr 1
    push_cast
    ring
  rw [e] at hbound
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hR0 _) (mul_nonneg hC
    (rademacherMean_nonneg _)) two_ne_zero).1 (by rw [mul_pow]; exact hbound)

end EllTwo

end

end B0206.Banach
